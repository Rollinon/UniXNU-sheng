/* SPDX-License-Identifier: BSD-2-Clause-Patent */
/* Exercise the GLINK byte order against an independent HMAC implementation. */
#include "../ShengChargeAuth.h"
#include <CommonCrypto/CommonHMAC.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void require(int ok, const char *message) {if (!ok) {fprintf(stderr, "%s\n", message); exit(1);}}
static uint32_t word(const uint8_t *p) {return (uint32_t)p[0] | (uint32_t)p[1]<<8 | (uint32_t)p[2]<<16 | (uint32_t)p[3]<<24;}
static void store(uint8_t *p, uint32_t value) {for (unsigned i=0;i<4;i++) p[i]=(uint8_t)(value>>(8*i));}
static void hmac(const uint8_t *key, uint32_t n, const uint8_t *message, uint32_t bytes, uint8_t digest[32]) {
    CCHmac(kCCHmacAlgSHA256, key, n, message, bytes, digest);
}
static void random_bytes(void *out, uint32_t bytes) {
    static uint8_t nonce;
    const uint8_t offset=bytes>1?++nonce:0;
    for (uint32_t i=0;i<bytes;i++) ((uint8_t *)out)[i]=(uint8_t)(17*i+offset);
}
static const uint8_t gauge_key[32] = {
    0x45,0xf0,0xf5,0xa0,0x23,0xb0,0x9a,0x74,0x37,0xd9,0xb8,0x5a,0x6e,0xa2,0x03,0x35,
    0x39,0x32,0x1d,0x54,0x37,0xb9,0x54,0x3f,0x3f,0x22,0x92,0xe0,0xc9,0x66,0xd6,0x75
};
static const char *const session_seeds[10] = {
    "d6e9770506c7f5f4df7a40008c7467b8", "09604eb9ad37e17bd6b2a4f2a3515984",
    "f6295ce3bde8678c9ffeab616098aba0", "ae0c8ee9b05ba233799badcb9fa22b41",
    "56b7470c9d6f22ca003e40326fa77eb5", "6019b457cd77fd5fedffdc3d0ed06106",
    "09e47c32760fb2facfc5843df0716465", "a601934c1403bfd955ebd77f509ba17f",
    "3e02b44e19dc24f438e62f026ade4aa7", "343d6b41b900beb4c8bf0e8fa7df8c13"
};
static const char *const adapter_keys[10] = {
    "5c4d4179da1501ed11747492e26083d96b8fbc73c82e7bdf5d3255c2a036a1dc",
    "4554ea907fc3250d2078bd6277d6cf0cb823e62258d087378af29c466b101026",
    "83d30625cb0f7ce6d49649ff4cfcf9cebe62469b57e31ba62d01de2810ff621a",
    "a1447305166b4a786df5ddd707a8360a7328ced7038487607fa21128a15d1864",
    "e4fb00afd15186af1a44502005d3d1b0b1e9d1a636a51c26349422e7dbadc273",
    "46b8cae9a46a3254ee551282cf07b7bb6b2ef12bf615463c239bb63b984e42a9",
    "eaf45b6ff3ccce769e82bd0b007b69c406a66b98f427a2bbe455d1ffcb1ecdcc",
    "e787db568b7d704d29cc50a2bb1e971f6f1fd7fe9604deb4d4a1a7a72c63ff42",
    "b5f704a75d0db54a0b5e731779949b321105adc9d5c0858c50efc9bf92892cf4",
    "df47cc3249833bdefeb4a04a257489fc7500d827b2b66b2689bded7ffe49465e"
};
static unsigned nibble(char c) {return c <= '9' ? (unsigned)(c - '0') : (unsigned)(c - 'a' + 10);}
static void unhex(uint8_t *out, const char *hex, unsigned count) {
    for (unsigned i = 0; i < count; ++i) out[i] = (uint8_t)(nibble(hex[2*i]) << 4 | nibble(hex[2*i+1]));
}
struct firmware {
    uint8_t gauge_challenge[2][32], adapter_challenge[16];
    uint32_t gauges, verified, pd_verified, vdm;
    unsigned seed_index, step, first_pdo2_step, first_host_step, first_svid_step;
    int corrupt, non_xiaomi, svid_zeros, pdo2_zeros, host_role_seen, require_host_for_svid, svid_stale;
};
static unsigned answer(struct firmware *f, const uint8_t *request, unsigned bytes, uint8_t *reply) {
    const uint32_t opcode=word(request+8), property=word(request+(bytes==24?16:12));
    memset(reply,0,52); store(reply,32778); store(reply+4,1); store(reply+8,opcode); store(reply+12,property);
    if (opcode==0x51) {
        if (property==1) memcpy(f->gauge_challenge[request[48]],request+16,32);
        else if (property==3 || property==0xa6) f->gauges|=property==3?1:2;
        else if (property>=0x0d && property<=0x11) {
            if (!f->non_xiaomi) f->vdm=property-0x0c;
            if (property==0x10) {
                unsigned matched=10;
                for (unsigned i=0;i<10;i++) {
                    uint8_t seed[16], wire[16];
                    unhex(seed,session_seeds[i],16);
                    for (unsigned j=0;j<16;j+=4)
                        for (unsigned k=0;k<4;k++) wire[j+k]=seed[j+3-k];
                    if (!memcmp(request+16,wire,16)) matched=i;
                }
                require(matched<10,"MiPPS session seed word order differs from Linux");
                f->seed_index=matched;
            }
            if (property==0x11)
                for (unsigned i=0;i<16;i++) f->adapter_challenge[i]=request[16+(i&~3u)+3-(i&3u)];
        } else if (property==0x12) f->verified=word(request+20);
        else if (property==0x14) f->vdm=8;
        else if (property==0x18) f->pd_verified=word(request+20);
        return 24;
    }
    if (property==1) {
        hmac(gauge_key,32,f->gauge_challenge[request[48]],32,reply+16); return 48;
    }
    if (property==0x11) {
        uint8_t message[20], digest[32];
        memcpy(message,f->adapter_challenge,16);
        memcpy(message+16,"\x12\x34\x56\x78",4);
        uint8_t key[32];
        unhex(key,adapter_keys[f->seed_index],32);
        hmac(key,32,message,20,digest);
        if (f->corrupt) digest[0]^=1;
        for (unsigned i=0;i<16;i++) reply[16+i]=digest[(i&~3u)+3-(i&3u)];
        return 32;
    }
    uint32_t value=0;
    if (property==3) value=f->gauges&1;
    else if (property==0xa6) value=(f->gauges>>1)&1;
    else if (property==0x17) {
        if (!f->first_svid_step) f->first_svid_step=++f->step;
        if (f->require_host_for_svid && !f->host_role_seen) value=0;
        else if (f->svid_zeros>0) {f->svid_zeros--; value=0;}
        else if (f->svid_stale>0) {f->svid_stale--; value=0x69258;}
        else value=f->non_xiaomi?0x8086:0x2717;
    } else if (property==0x19) {
        if (!f->first_pdo2_step) f->first_pdo2_step=++f->step;
        if (f->pdo2_zeros>0) {f->pdo2_zeros--; value=0;}
        else value=0x2d12c;
    } else if (property==0x1a) value=f->vdm;
    else if (property==0x16) value=0x12345678;
    store(reply+16,value); return 24;
}
static void complete(ShengChargeAuth *a, struct firmware *f, uint64_t *time) {
    unsigned guard=0; uint64_t now=*time;
    while (a->state!=ChargeDone && a->state!=ChargeFailed && guard++<4000) {
        uint8_t request[52], reply[52];
        if (a->state==ChargeHostRole) {
            if (!f->first_host_step) f->first_host_step=++f->step;
            a->host_ready=1; f->host_role_seen=1;
        }
        if (now<a->due_ms) now=a->due_ms;
        unsigned bytes=sheng_charge_auth_next(a,now,request);
        if (!bytes) {now++; continue;}
        unsigned n=answer(f,request,bytes,reply);
        if (guard==1) {
            store(reply+12,0xa6);
            require(!sheng_charge_auth_receive(a,reply,n,now) && a->pending,"Unrelated GLINK answer consumed the authentication request");
            store(reply+12,3);
        }
        require(sheng_charge_auth_receive(a,reply,n,now),"Authentication reply was not accepted");
    }
    require(guard<4000 && f->gauges==3,"Fuel-gauge authentication did not complete");
    require(f->pd_verified==(uint32_t)(!f->corrupt && !f->non_xiaomi) && f->verified==f->pd_verified,
            "Adapter authentication published an incorrect verification result");
    require(a->state==(uint32_t)((f->corrupt || (f->non_xiaomi && a->svid_fallback))?ChargeFailed:ChargeDone),
            "Authentication did not reach its expected final state");
    *time=now;
}
static void run(struct firmware *f) {
    ShengChargeAuth a;
    const ShengChargeCrypto crypto={random_bytes,hmac};
    sheng_charge_auth_init(&a,&crypto); sheng_charge_auth_observe(&a,1,8,0);
    uint64_t now=0;
    complete(&a,f,&now);
    sheng_charge_auth_observe(&a,0,0,now);
    sheng_charge_auth_observe(&a,1,1,now);
    require(!a.online && !a.pending,"Reconnecting to a computer retained the prior PD authentication");
}
static void reconnect(void) {
    ShengChargeAuth a;
    const ShengChargeCrypto crypto={random_bytes,hmac};
    struct firmware old={0}, replacement={.non_xiaomi=1};
    uint8_t request[52], reply[52], ordinary[24]={0}; uint64_t now=0;
    sheng_charge_auth_init(&a,&crypto); sheng_charge_auth_observe(&a,1,8,now);
    while (a.state!=ChargeGaugeDigest || !a.pending) {
        if (now<a.due_ms) now=a.due_ms;
        unsigned n=sheng_charge_auth_next(&a,now,request);
        if (!n) continue;
        if (a.state==ChargeGaugeDigest) break;
        unsigned bytes=answer(&old,request,n,reply);
        sheng_charge_auth_receive(&a,reply,bytes,now);
    }
    store(ordinary,32778); store(ordinary+4,1); store(ordinary+8,0x50); store(ordinary+12,3); store(ordinary+16,1);
    require(!sheng_charge_auth_receive(&a,ordinary,sizeof ordinary,now) && a.pending,
            "A normal battery property response consumed a pending gauge digest");
    ShengChargeAuth short_reply=a;
    store(ordinary+12,1);
    sheng_charge_auth_receive(&short_reply,ordinary,sizeof ordinary,now);
    require(!short_reply.gauge_verified && short_reply.state!=ChargeGaugeMark,
            "A scalar acknowledgement was accepted as a fuel-gauge digest");
    unsigned bytes=answer(&old,request,52,reply);
    sheng_charge_auth_reconnect(&a,now); sheng_charge_auth_observe(&a,1,8,now);
    require(!sheng_charge_auth_next(&a,now,request),"Replacement attachment bypassed an outstanding GLINK exchange");
    sheng_charge_auth_receive(&a,reply,bytes,now);
    require(!a.pending && !a.gauge_verified && !a.adapter_verified,
            "Retired digest reply authenticated the replacement attachment");
    complete(&a,&replacement,&now);
    // A second PD source is reported connected without an intermediate offline
    // battery sample. A new connector generation must run authentication again.
    struct firmware second={0};
    sheng_charge_auth_reconnect(&a,now); sheng_charge_auth_observe(&a,1,8,now);
    complete(&a,&second,&now);
    require(a.generation==3 && a.adapter_verified,"PD-to-PD replacement did not authenticate the new source");
    // Retiring a request that never answers releases its slot at the existing
    // timeout, while preserving the replacement attachment's unverified state.
    sheng_charge_auth_reconnect(&a,now); sheng_charge_auth_observe(&a,1,8,now);
    sheng_charge_auth_next(&a,now,request);
    sheng_charge_auth_reconnect(&a,now); sheng_charge_auth_observe(&a,1,8,now);
    sheng_charge_auth_timeout(&a,now+2000);
    require(!a.pending && !a.gauge_verified && !a.adapter_verified,
            "Retired request timeout retained an authenticated attachment");
    unsigned requests=0;
    unsigned rounds=0;
    while (a.state!=ChargeFailed && rounds++<100) {
        if (now<a.due_ms) now=a.due_ms;
        if (sheng_charge_auth_next(&a,now,request)) {
            now+=2000; sheng_charge_auth_timeout(&a,now); requests++;
        }
    }
    require(a.state==ChargeFailed && !a.gauge_verified && !a.adapter_verified && requests<100,
            "Unresponsive GLINK did not end authentication without publishing verification");
}
static void delayed_svid_and_throttle(void) {
    ShengChargeAuth a;
    const ShengChargeCrypto crypto={random_bytes,hmac};
    // Exact Xiaomi 120W behavior: PDO2 (0x2d12c) is valid, SVID is 0 until after DR_Swap to host role,
    // plus 2 delayed zero reads of SVID and 1 delayed zero read of PDO2.
    struct firmware delayed={.svid_zeros=2, .pdo2_zeros=1, .require_host_for_svid=1};
    sheng_charge_auth_init(&a,&crypto); sheng_charge_auth_observe(&a,1,6,0);
    uint64_t now=0;
    complete(&a,&delayed,&now);
    require(delayed.host_role_seen && a.adapter_verified==1 && a.retries==3,
            "Host-role-first Xiaomi 120W flow did not authenticate after delayed PDO2/SVID");
    require(delayed.first_pdo2_step>0 && delayed.first_host_step>delayed.first_pdo2_step &&
            delayed.first_svid_step>delayed.first_host_step,
            "PR #166 ordering violated: expected PDO2 before Host/DFP before SVID discovery");
    // Diagnostic refresh must be throttled for 30 s after ChargeDone.
    uint8_t request[52];
    sheng_charge_auth_observe(&a,1,6,now+1000);
    require(sheng_charge_auth_next(&a,now+1000,request)==0,"Diagnostics re-ran before 30 s throttle window");
    // Wake refresh clears the 30 s diagnostic throttle when due_ms is pulled forward.
    ShengChargeAuth wake_copy=a;
    wake_copy.due_ms=now+1000;
    require(sheng_charge_auth_next(&wake_copy,now+1000,request)==24 && wake_copy.state==ChargeDiagnostics,
            "Wake refresh did not trigger immediate diagnostics");
    require(sheng_charge_auth_next(&a,now+30000,request)==24,"Diagnostics did not run after 30 s throttle window");
    // Permanent PDO2==0 (e.g. Mac/PC 5V port) must stop cleanly without requesting host role,
    // and bounded background re-probes stop after 3 backoff attempts (15s, 30s, 60s).
    struct firmware no_pdo2={.pdo2_zeros=100, .non_xiaomi=1};
    sheng_charge_auth_init(&a,&crypto); sheng_charge_auth_observe(&a,1,6,0);
    now=0;
    complete(&a,&no_pdo2,&now);
    require(!no_pdo2.host_role_seen && !a.adapter_verified && a.retries==5 && a.state==ChargeDone,
            "Zero PDO2 partner unexpectedly requested host role or failed to converge");
    require(a.pdo2_reprobe_due_ms != 0 && sheng_charge_auth_wait_ms(&a, now) > 0,
            "Initial zero PDO2 did not schedule background re-probe");
    for (unsigned rp = 0; rp < 3; ++rp) {
        now = a.pdo2_reprobe_due_ms;
        for (unsigned g = 0; g < 200; ++g) {
            uint8_t req[52], rep[52];
            if (g > 0 && (a.state == ChargeDone || a.state == ChargeFailed)) break;
            if (now < a.due_ms) now = a.due_ms;
            unsigned bn = sheng_charge_auth_next(&a, now, req);
            if (!bn) {now++; continue;}
            if (g == 0)
                require(bn == 24 && a.state == ChargeAdapterCheck && word(req + 16) == 0x19 && a.pdo2_reprobes == rp + 1,
                        "Background PDO2 re-probe did not issue 0x19 read");
            unsigned rn = answer(&no_pdo2, req, bn, rep);
            require(sheng_charge_auth_receive(&a, rep, rn, now), "Background PDO2 re-probe reply rejected");
        }
        require(!no_pdo2.host_role_seen && !a.adapter_verified && a.state == ChargeDone && a.pdo2_reprobes == rp + 1,
                "Background PDO2 re-probe count or state mismatch");
    }
    require(a.pdo2_reprobe_due_ms == 0 && sheng_charge_auth_wait_ms(&a, now) == 0,
            "Background PDO2 re-probes did not stop cleanly after 3 attempts");
    // Transient PDO2==0 during PD reconnect (exceeding initial 2.5 s window) must recover on re-probe.
    struct firmware late_pdo2={.pdo2_zeros=6, .require_host_for_svid=1};
    sheng_charge_auth_init(&a,&crypto); sheng_charge_auth_observe(&a,1,6,0);
    now=0;
    for (unsigned g = 0; g < 200 && a.state != ChargeDone && a.state != ChargeFailed; ++g) {
        uint8_t req[52], rep[52];
        if (now < a.due_ms) now = a.due_ms;
        unsigned bn = sheng_charge_auth_next(&a, now, req);
        if (!bn) continue;
        unsigned rn = answer(&late_pdo2, req, bn, rep);
        require(sheng_charge_auth_receive(&a, rep, rn, now), "Late PDO2 initial reply rejected");
    }
    require(!a.adapter_verified && a.state==ChargeDone && a.pdo2_reprobe_due_ms != 0,
            "Transient zero PDO2 should enter ChargeDone with scheduled re-probe");
    now = a.pdo2_reprobe_due_ms;
    for (unsigned g = 0; g < 400; ++g) {
        uint8_t req[52], rep[52];
        if (g > 0 && (a.state == ChargeDone || a.state == ChargeFailed)) break;
        if (a.state == ChargeHostRole) {a.host_ready = 1; late_pdo2.host_role_seen = 1;}
        if (now < a.due_ms) now = a.due_ms;
        unsigned bn = sheng_charge_auth_next(&a, now, req);
        if (!bn) {now++; continue;}
        if (g == 0)
            require(bn == 24 && a.state == ChargeAdapterCheck && word(req + 16) == 0x19,
                    "Late PDO2 re-probe did not issue 0x19 read");
        unsigned rn = answer(&late_pdo2, req, bn, rep);
        require(sheng_charge_auth_receive(&a, rep, rn, now), "Late PDO2 re-probe reply rejected");
    }
    require(late_pdo2.host_role_seen && a.adapter_verified==1 && a.state==ChargeDone && a.pdo2_reprobe_due_ms == 0,
            "Delayed PD reconnect PDO2 did not recover via background re-probe");
    // Permanent SVID==0 after host role must stop cleanly after 5 bounded retries.
    struct firmware no_svid={.svid_zeros=100, .non_xiaomi=1};
    sheng_charge_auth_init(&a,&crypto); sheng_charge_auth_observe(&a,1,6,0);
    now=0;
    complete(&a,&no_svid,&now);
    require(no_svid.host_role_seen && !a.adapter_verified && a.retries==5 && a.state==ChargeDone,
            "Permanent SVID=0 did not stop cleanly after 5 retries");
    // Stale non-Xiaomi SVID right after the DFP role swap must be re-read before VDM.
    struct firmware stale_svid={.svid_stale=2, .require_host_for_svid=1};
    sheng_charge_auth_init(&a,&crypto); sheng_charge_auth_observe(&a,1,8,0);
    now=0;
    complete(&a,&stale_svid,&now);
    require(stale_svid.host_role_seen && stale_svid.svid_stale==0 && a.adapter_verified==1 &&
            !a.svid_fallback && a.svid_stale_tries==2 && a.state==ChargeDone,
            "Stale SVID 0x69258 did not converge to MiPPS after re-reads");
    // A non-Xiaomi adapter that never answers UVDM after the stale-SVID window fails without verification.
    struct firmware wrong_svid={.non_xiaomi=1, .require_host_for_svid=1};
    sheng_charge_auth_init(&a,&crypto); sheng_charge_auth_observe(&a,1,8,0);
    now=0;
    complete(&a,&wrong_svid,&now);
    require(wrong_svid.host_role_seen && a.svid_fallback==1 && !a.adapter_verified &&
            a.state==ChargeFailed && wrong_svid.pd_verified==0,
            "Non-Xiaomi adapter fallback published verification or skipped failure");
}
static void sharkywoa_parity(void) {
    ShengChargeAuth a;
    const ShengChargeCrypto crypto = {random_bytes, hmac};
    uint8_t request[52], reply[52];

    /* 1. Already PD_VERIFIED=1 && FASTCHGMODE=1 skips PDO2/HostRole/VDM completely. */
    {
        sheng_charge_auth_init(&a, &crypto);
        sheng_charge_auth_observe(&a, 1, 6, 0);
        uint64_t now = 0;
        unsigned saw_pdo2 = 0, saw_vdm = 0, saw_pd_ver = 0, saw_fastchg = 0;
        for (unsigned g = 0; g < 100 && a.state != ChargeDone; ++g) {
            if (now < a.due_ms) now = a.due_ms;
            unsigned n = sheng_charge_auth_next(&a, now, request);
            if (!n) continue;
            uint32_t op = word(request + 8), prop = word(request + (n == 24 ? 16 : 12));
            if (a.state == ChargeCheckPdVerified && prop == 0x18 && op == 0x50) saw_pd_ver = 1;
            if (a.state == ChargeCheckFastchg && prop == 0x2b && op == 0x50) saw_fastchg = 1;
            if (a.state == ChargeAdapterCheck && prop == 0x19 && op == 0x50) saw_pdo2 = 1;
            if (op == 0x51 && prop >= 0x0d && prop <= 0x11) saw_vdm = 1;
            memset(reply, 0, sizeof reply);
            store(reply, 32778); store(reply + 4, 1); store(reply + 8, op); store(reply + 12, prop);
            if (op == 0x50 && (prop == 3 || prop == 0xa6 || prop == 0x18 || prop == 0x2b)) store(reply + 16, 1);
            require(sheng_charge_auth_receive(&a, reply, 24, now), "already-verified reply rejected");
        }
        require(saw_pd_ver && saw_fastchg && !saw_pdo2 && !saw_vdm && a.adapter_verified == 1 && a.state == ChargeDone,
                "PD_VERIFIED=1 && FASTCHGMODE=1 did not skip VDM");
    }

    /* 2. PD_VERIFIED=1 && FASTCHGMODE=0 falls through to PDO2. */
    {
        sheng_charge_auth_init(&a, &crypto);
        sheng_charge_auth_observe(&a, 1, 6, 0);
        uint64_t now = 0;
        unsigned saw_pdo2 = 0;
        for (unsigned g = 0; g < 20 && !saw_pdo2; ++g) {
            if (now < a.due_ms) now = a.due_ms;
            unsigned n = sheng_charge_auth_next(&a, now, request);
            if (!n) continue;
            uint32_t op = word(request + 8), prop = word(request + (n == 24 ? 16 : 12));
            if (a.state == ChargeAdapterCheck && prop == 0x19 && op == 0x50) {saw_pdo2 = 1; break;}
            memset(reply, 0, sizeof reply);
            store(reply, 32778); store(reply + 4, 1); store(reply + 8, op); store(reply + 12, prop);
            if (op == 0x50 && (prop == 3 || prop == 0xa6 || prop == 0x18)) store(reply + 16, 1);
            sheng_charge_auth_receive(&a, reply, 24, now);
        }
        require(saw_pdo2, "PD_VERIFIED=1 && FASTCHGMODE=0 did not proceed to PDO2");
    }

    /* 3. HostRole timeout (3000 ms) and host_ready < 0 both fall back to SVID (0x17); -16 aborts cleanly. */
    for (int mode = 0; mode < 3; ++mode) {
        sheng_charge_auth_init(&a, &crypto);
        sheng_charge_auth_observe(&a, 1, 6, 0);
        uint64_t now = 0;
        unsigned saw_svid = 0;
        uint64_t host_entered = 0;
        for (unsigned g = 0; g < 120 && a.state != ChargeDone && a.state != ChargeFailed && !saw_svid; ++g) {
            if (a.state == ChargeHostRole) {
                if (!host_entered) host_entered = now;
                if (mode == 0) a.host_ready = 0;          /* timeout after 3000 ms */
                else if (mode == 1) a.host_ready = -95;   /* SET_UOR error -> fallback */
                else a.host_ready = -16;                  /* DP Alt-Mode guard -> abort */
            }
            if (now < a.due_ms) now = a.due_ms;
            unsigned n = sheng_charge_auth_next(&a, now, request);
            if (!n) continue;
            uint32_t op = word(request + 8), prop = word(request + (n == 24 ? 16 : 12));
            if (prop == 0x17 && op == 0x50 && a.state == ChargeAdapterCheck) {saw_svid = 1; break;}
            memset(reply, 0, sizeof reply);
            store(reply, 32778); store(reply + 4, 1); store(reply + 8, op); store(reply + 12, prop);
            if (op == 0x50 && (prop == 3 || prop == 0xa6)) store(reply + 16, 1);
            else if (op == 0x50 && prop == 0x19) store(reply + 16, 0x2d12c);
            sheng_charge_auth_receive(&a, reply, 24, now);
        }
        if (mode == 0) {
            require(saw_svid && (now - host_entered) == 3000, "HostRole timeout did not fall back to SVID at 3000 ms");
        } else if (mode == 1) {
            require(saw_svid, "HostRole error (-95) did not fall back to SVID");
        } else {
            require(!saw_svid && a.state == ChargeFailed && a.result == -16, "DP Alt-Mode (-16) did not abort cleanly");
        }
    }

    /* 4. VDM5 waits 500 ms after VDM4, digest 0x11 waits 500 ms after VDM5, transient VdmState err keeps polling,
     *    and AdapterId retries 14 zeros and succeeds on the 15th read. */
    {
        struct firmware fw = {0};
        unsigned id_reads = 0, vdm_err_injected = 0;
        uint64_t vdm4_ok_at = 0, vdm5_sent_at = 0, vdm5_ok_at = 0, digest_sent_at = 0;
        sheng_charge_auth_init(&a, &crypto);
        sheng_charge_auth_observe(&a, 1, 6, 0);
        uint64_t now = 0;
        for (unsigned g = 0; g < 300 && a.state != ChargeDone && a.state != ChargeFailed; ++g) {
            if (a.state == ChargeHostRole) a.host_ready = 1;
            if (now < a.due_ms) now = a.due_ms;
            unsigned n = sheng_charge_auth_next(&a, now, request);
            if (!n) continue;
            uint32_t op = word(request + 8), prop = word(request + (n == 24 ? 16 : 12));
            if (op == 0x51 && prop == 0x11) vdm5_sent_at = now;
            if (op == 0x50 && prop == 0x11) digest_sent_at = now;
            unsigned rn = answer(&fw, request, n, reply);
            if (a.state == ChargeVdmState && op == 0x50 && prop == 0x1a && a.vdm_command == 2 && !vdm_err_injected) {
                vdm_err_injected = 1;
                store(reply + 20, 5); /* transient error */
            } else if (a.state == ChargeAdapterId && op == 0x50 && prop == 0x16 && id_reads++ < 14) {
                store(reply + 16, 0);
            }
            require(sheng_charge_auth_receive(&a, reply, rn, now), "timing test reply rejected");
            if (op == 0x50 && prop == 0x1a && fw.vdm == 4 && !vdm4_ok_at) vdm4_ok_at = now;
            if (op == 0x50 && prop == 0x1a && fw.vdm == 5 && !vdm5_ok_at) vdm5_ok_at = now;
        }
        require(a.state == ChargeDone && a.adapter_verified == 1 && id_reads == 15,
                "AdapterId 15-try retry or transient VdmState poll failed");
        require(vdm4_ok_at && vdm5_sent_at - vdm4_ok_at == 500, "VDM5 did not wait 500 ms after VDM4");
        require(vdm5_ok_at && digest_sent_at - vdm5_ok_at == 500, "VDM digest (0x11) did not wait 500 ms after VDM5");
    }

    /* 5. Whole-MiPPS retry (3 attempts x 1000 ms) on HMAC mismatch: succeeds on 2nd attempt, gives up after 3rd. */
    {
        struct firmware flaky = {.corrupt = 1};
        unsigned pd_marks = 0;
        sheng_charge_auth_init(&a, &crypto);
        sheng_charge_auth_observe(&a, 1, 6, 0);
        uint64_t now = 0;
        for (unsigned g = 0; g < 600 && a.state != ChargeDone && a.state != ChargeFailed; ++g) {
            if (a.state == ChargeHostRole) a.host_ready = 1;
            if (now < a.due_ms) now = a.due_ms;
            unsigned n = sheng_charge_auth_next(&a, now, request);
            if (!n) continue;
            uint32_t op = word(request + 8), prop = word(request + (n == 24 ? 16 : 12));
            if (op == 0x51 && prop == 0x18) {
                pd_marks++;
                if (pd_marks == 1) flaky.corrupt = 0; /* 2nd attempt succeeds */
            }
            unsigned rn = answer(&flaky, request, n, reply);
            sheng_charge_auth_receive(&a, reply, rn, now);
        }
        require(pd_marks == 2 && a.mipps_attempts == 1 && a.adapter_verified == 1 && a.state == ChargeDone,
                "Whole-MiPPS retry did not recover on 2nd attempt");

        struct firmware bad = {.corrupt = 1};
        pd_marks = 0;
        sheng_charge_auth_init(&a, &crypto);
        sheng_charge_auth_observe(&a, 1, 6, 0);
        now = 0;
        for (unsigned g = 0; g < 900 && a.state != ChargeDone && a.state != ChargeFailed; ++g) {
            if (a.state == ChargeHostRole) a.host_ready = 1;
            if (now < a.due_ms) now = a.due_ms;
            unsigned n = sheng_charge_auth_next(&a, now, request);
            if (!n) continue;
            uint32_t op = word(request + 8), prop = word(request + (n == 24 ? 16 : 12));
            if (op == 0x51 && prop == 0x18) pd_marks++;
            unsigned rn = answer(&bad, request, n, reply);
            sheng_charge_auth_receive(&a, reply, rn, now);
        }
        require(pd_marks == 3 && a.mipps_attempts == 2 && !a.adapter_verified && a.state == ChargeFailed,
                "Whole-MiPPS retry did not stop cleanly after 3 attempts");
    }

    /* 6. FG1 fails 10 initial tries -> continues to FG2 + MiPPS -> schedules 1 late FG1 retry at +15000 ms. */
    {
        struct firmware f = {0};
        unsigned fg1_challenges = 0, allow_fg1 = 0;
        sheng_charge_auth_init(&a, &crypto);
        sheng_charge_auth_observe(&a, 1, 6, 0);
        uint64_t now = 0;
        for (unsigned g = 0; g < 400 && a.state != ChargeDone && a.state != ChargeFailed; ++g) {
            if (a.state == ChargeHostRole) a.host_ready = 1;
            if (now < a.due_ms) now = a.due_ms;
            unsigned n = sheng_charge_auth_next(&a, now, request);
            if (!n) continue;
            uint32_t op = word(request + 8), prop = word(request + (n == 24 ? 16 : 12));
            if (op == 0x51 && prop == 1 && request[48] == 0) fg1_challenges++;
            unsigned rn = answer(&f, request, n, reply);
            if (op == 0x50 && prop == 1 && request[48] == 0 && !allow_fg1) reply[16] ^= 1;
            sheng_charge_auth_receive(&a, reply, rn, now);
        }
        require(fg1_challenges == 10 && a.fg1_failed && !(a.gauge_verified & 1u) && (a.gauge_verified & 2u) &&
                a.adapter_verified == 1 && a.fg1_late_due_ms != 0,
                "FG1 10-try failure did not continue to FG2/MiPPS and schedule late FG1 retry");
        require(sheng_charge_auth_wait_ms(&a, now) > 0, "wait_ms ignored pending late FG1 retry");
        /* Pull late retry forward by advancing past fg1_late_due_ms and allow FG1 to succeed. */
        allow_fg1 = 1;
        now = a.fg1_late_due_ms;
        for (unsigned g = 0; g < 100 && !(a.gauge_verified & 1u); ++g) {
            if (now < a.due_ms) now = a.due_ms;
            unsigned n = sheng_charge_auth_next(&a, now, request);
            if (!n) continue;
            unsigned rn = answer(&f, request, n, reply);
            sheng_charge_auth_receive(&a, reply, rn, now);
        }
        require(a.fg1_late_done && (a.gauge_verified & 3u) == 3u, "Late FG1 retry did not verify FG1");
    }
}
static void vdm_retry_and_diagnostics(void) {
    ShengChargeAuth a;
    const ShengChargeCrypto crypto = {random_bytes, hmac};
    uint8_t request[52], reply[52];

    /* A UVDM exchange that stalls at VDM2 retries directly from VDM1 with a new seed
     * instead of re-discovering PDO2/SVID, and records the observed 0x1a value. */
    {
        struct firmware f = {0};
        unsigned pdo2_reads = 0, svid_reads = 0, vdm1_writes = 0, max_vdm_retries = 0;
        sheng_charge_auth_init(&a, &crypto);
        sheng_charge_auth_observe(&a, 1, 8, 0);
        uint64_t now = 0;
        for (unsigned g = 0; g < 3000 && a.state != ChargeDone && a.state != ChargeFailed; ++g) {
            if (a.state == ChargeHostRole) a.host_ready = 1;
            if (a.vdm_retries > max_vdm_retries) max_vdm_retries = a.vdm_retries;
            if (now < a.due_ms) now = a.due_ms;
            unsigned n = sheng_charge_auth_next(&a, now, request);
            if (!n) continue;
            uint32_t op = word(request + 8), prop = word(request + (n == 24 ? 16 : 12));
            if (op == 0x50 && prop == 0x19) pdo2_reads++;
            if (op == 0x50 && prop == 0x17) svid_reads++;
            if (op == 0x51 && prop == 0x0d) vdm1_writes++;
            unsigned rn = answer(&f, request, n, reply);
            if (a.state == ChargeVdmState && op == 0x50 && prop == 0x1a) store(reply + 16, 0);
            require(sheng_charge_auth_receive(&a, reply, rn, now), "stalled VDM reply rejected");
        }
        require(vdm1_writes >= 10 && max_vdm_retries >= 3 && a.vdm_seen == 0 &&
                a.vdm_polls > 0 && a.vdm_seen_mask == 1u && a.state == ChargeFailed,
                "Stalled UVDM did not retry directly, record 0x1a diagnostics or terminate cleanly");
        require(pdo2_reads <= 4 && svid_reads <= 5,
                "Direct VDM retries unnecessarily re-discovered PDO2/SVID");
    }
    /* After two stalled exchanges, the third direct VDM retry succeeds. */
    {
        struct firmware f = {0};
        unsigned vdm1_writes = 0;
        sheng_charge_auth_init(&a, &crypto);
        sheng_charge_auth_observe(&a, 1, 8, 0);
        uint64_t now = 0;
        for (unsigned g = 0; g < 900 && a.state != ChargeDone && a.state != ChargeFailed; ++g) {
            if (a.state == ChargeHostRole) a.host_ready = 1;
            if (now < a.due_ms) now = a.due_ms;
            unsigned n = sheng_charge_auth_next(&a, now, request);
            if (!n) continue;
            uint32_t op = word(request + 8), prop = word(request + (n == 24 ? 16 : 12));
            if (op == 0x51 && prop == 0x0d) vdm1_writes++;
            unsigned rn = answer(&f, request, n, reply);
            if (a.state == ChargeVdmState && op == 0x50 && prop == 0x1a && vdm1_writes < 3) store(reply + 16, 0);
            require(sheng_charge_auth_receive(&a, reply, rn, now), "recovering VDM reply rejected");
        }
        require(vdm1_writes == 3 && a.vdm_retries == 2 && a.adapter_verified == 1 && a.state == ChargeDone,
                "MiPPS did not recover on the third direct VDM attempt");
    }
}
int main(void) {
    struct firmware authentic={.require_host_for_svid=1}, mismatch={.corrupt=1, .require_host_for_svid=1}, standard_pps={.non_xiaomi=1};
    run(&authentic); run(&mismatch); run(&standard_pps);
    reconnect();
    delayed_svid_and_throttle();
    sharkywoa_parity();
    vdm_retry_and_diagnostics();
    puts("PASS charge authentication: Linux word order, HMAC, PPS, host-role-before-SVID, replacement sources, delayed retry, diagnostic throttle, direct VDM retry and SharkyWoA 1:1 parity");
}
