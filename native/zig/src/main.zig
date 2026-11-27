// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Zero-dependency Zig 0.17.0 exact u128 verifier for Pillars I & IV.
const std = @import("std");

fn bitLen(x: u64) u6 {
    if (x == 0) return 0;
    return @intCast(64 - @clz(x));
}

fn runAutoGeneric(comptime n_om: usize, comptime n_c: usize, om_table: [n_om]u8, x: [n_c]u64) u128 {
    var nbits: u6 = 0;
    for (x) |v| {
        const b = bitLen(v);
        if (b > nbits) nbits = b;
    }
    const n_states: usize = @as(usize, 1) << n_c;
    var states: [256]u128 = @splat(0);
    var nxt: [256]u128 = @splat(0);
    states[n_states - 1] = 1;

    var step: usize = nbits;
    while (step > 0) {
        step -= 1;
        const sh: u6 = @intCast(step);
        var b_mask: u8 = 0;
        for (0..n_c) |i| {
            if (((x[i] >> sh) & 1) != 0) {
                b_mask |= @as(u8, 1) << @intCast(i);
            }
        }
        @memset(nxt[0..n_states], 0);
        for (0..n_states) |t| {
            const cnt = states[t];
            if (cnt == 0) continue;
            const tu8: u8 = @intCast(t);
            const mz: u8 = tu8 & ~b_mask;
            const cb: u8 = tu8 & b_mask;
            for (om_table) |om| {
                if ((mz & om) != 0) continue;
                const t2: u8 = mz | (cb & om);
                nxt[t2] += cnt;
            }
        }
        @memcpy(states[0..n_states], nxt[0..n_states]);
    }
    return states[0];
}

pub fn f2Auto(a2: u64, a3: u64) u128 {
    const om = [4]u8{ 0x00, 0x05, 0x06, 0x03 };
    return runAutoGeneric(4, 3, om, .{ a2, a3, a3 });
}

pub fn f3Auto(a0: u64, a1: u64, a2: u64) u128 {
    const om = [8]u8{ 0x00, 0x09, 0x0A, 0x03, 0x0C, 0x05, 0x06, 0x0F };
    return runAutoGeneric(8, 4, om, .{ a0, a1, a2, a2 });
}

pub fn f123Auto(q1: u64, q2: u64, q3: u64) u128 {
    const om = [8]u8{ 0x00, 0x59, 0x6A, 0x33, 0x74, 0x2D, 0x1E, 0x47 };
    return runAutoGeneric(8, 7, om, .{ q1, q2, q3, q2, q3, q3, q3 });
}

pub fn f4Auto(a0: u64, a1: u64, a2: u64, a3: u64) u128 {
    const om = [16]u8{
        0x00, 0x71, 0xB2, 0xC3, 0xD4, 0xA5, 0x66, 0x17,
        0xE8, 0x99, 0x5A, 0x2B, 0x3C, 0x4D, 0x8E, 0xFF,
    };
    return runAutoGeneric(16, 8, om, .{ a0, a1, a2, a3, a2, a3, a3, a3 });
}

pub fn nCbAuto(r: [4]u64, s: [4]u64) u128 {
    const om = [16]u8{
        0x00, 0x71, 0xB2, 0xC3, 0xD4, 0xA5, 0x66, 0x17,
        0xE8, 0x99, 0x5A, 0x2B, 0x3C, 0x4D, 0x8E, 0xFF,
    };
    return runAutoGeneric(16, 8, om, .{ r[0], r[1], r[2], s[0], r[3], s[1], s[2], s[3] });
}

pub fn b20Exact(r: [4]u64, s: [4]u64) u128 {
    const v = [8]u64{ r[0], r[1], r[2], r[3], s[0], s[1], s[2], s[3] };
    var has = false;
    var best: u128 = 0;
    for (0..8) |a| {
        for (a + 1..8) |b| {
            for (b + 1..8) |c| {
                for (c + 1..8) |d| {
                    if ((a ^ b ^ c ^ d) == 0) continue;
                    const p: u128 = @as(u128, v[a]) * @as(u128, v[b]) * @as(u128, v[c]) * @as(u128, v[d]);
                    if (!has or p < best) {
                        best = p;
                        has = true;
                    }
                }
            }
        }
    }
    return best;
}

pub fn eXorRec(r: u64) u128 {
    if (r <= 1) return r;
    const m: u64 = @as(u64, 1) << (bitLen(r - 1) - 1);
    const t: u64 = r - m;
    const m128: u128 = m;
    const t128: u128 = t;
    return m128 * m128 * m128 + 6 * m128 * t128 * t128 + eXorRec(t);
}

pub fn n4Rec(r: u64) u128 {
    if (r <= 1) return r;
    const m: u64 = @as(u64, 1) << (bitLen(r - 1) - 1);
    const t: u64 = r - m;
    const m128: u128 = m;
    const m4 = m128 * m128 * m128 * m128;
    return m4 + 14 * m128 * eXorRec(t) + n4Rec(t);
}

pub fn verifyPillar4Prime(p: u64, nu: u64) bool {
    if (p < 5 or (nu % p) == 0) return false;
    for (0..p) |x| {
        if ((x * x) % p == nu % p) return false;
    }
    for (0..p) |a0| {
        for (0..p) |a1| {
            if (a0 == 0 and a1 == 0) continue;
            if ((a0 * a0) % p == (nu * ((a1 * a1) % p)) % p) return false;
        }
    }
    const p128: u128 = p;
    const p2 = p128 * p128;
    const p4 = p2 * p2;
    const p6 = p4 * p2;
    return (p4 * p4 + (p4 - p2) * p4) == p6 * (2 * p2 - 1);
}

fn fnv1aMixU64(h_in: u64, v: u64) u64 {
    var h = h_in;
    var k: usize = 0;
    while (k < 8) : (k += 1) {
        const sh: u6 = @intCast(k * 8);
        h ^= (v >> sh) & 0xFF;
        h *%= 1099511628211;
    }
    return h;
}

fn fnv1aMixU128(h: u64, v: u128) u64 {
    const lo: u64 = @truncate(v);
    const hi: u64 = @truncate(v >> 64);
    return fnv1aMixU64(fnv1aMixU64(h, lo), hi);
}

fn batch1000ParityDigest() struct { ok: bool, digest: u64 } {
    var rng: u64 = 0x2026112700000001;
    var h: u64 = 14695981039346656037;
    for (0..1000) |_| {
        var r: [4]u64 = undefined;
        var s: [4]u64 = undefined;
        for (0..4) |i| {
            rng = rng *% 6364136223846793005 +% 1442695040888963407;
            r[i] = ((rng >> 32) % 1024) + 1;
        }
        for (0..4) |i| {
            rng = rng *% 6364136223846793005 +% 1442695040888963407;
            s[i] = ((rng >> 32) % 1024) + 1;
        }
        var a = r;
        std.mem.sort(u64, &a, {}, std.sort.asc(u64));
        const b = b20Exact(r, s);
        const n = nCbAuto(r, s);
        const fv4 = f4Auto(a[0], a[1], a[2], a[3]);
        const fv123 = f123Auto(a[1], a[2], a[3]);
        if (b > 3 * n or 2 * b > 5 * n or fv123 != f4Auto(1, a[1], a[2], a[3])) {
            return .{ .ok = false, .digest = 0 };
        }
        h = fnv1aMixU128(h, b);
        h = fnv1aMixU128(h, n);
        h = fnv1aMixU128(h, fv4);
        h = fnv1aMixU128(h, fv123);
    }
    return .{ .ok = true, .digest = h };
}

pub fn main(init: std.process.Init) !void {
    const f4_21 = f4Auto(21, 21, 21, 21);
    const f4_43 = f4Auto(43, 43, 43, 43);
    const f4_175629 = f4Auto(175629, 175629, 175629, 175629);
    const n4_175629 = n4Rec(175629);
    const f123_347 = f123Auto(3, 4, 7);
    const f123_22 = f123Auto(22, 22, 22);

    const sr = [4]u64{ 13, 19, 23, 29 };
    const ss = [4]u64{ 17, 21, 27, 31 };
    const sb20 = b20Exact(sr, ss);
    const sncb = nCbAuto(sr, ss);

    const primes = [16]u64{ 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61 };
    const nus = [16]u64{ 2, 3, 2, 2, 3, 2, 5, 2, 3, 2, 6, 3, 5, 2, 2, 2 };
    var p4_ok: usize = 0;
    for (0..16) |i| {
        if (verifyPillar4Prime(primes[i], nus[i])) p4_ok += 1;
    }

    const batch = batch1000ParityDigest();

    const all_ok = (f4_21 == 85_785) and (f4_43 == 1_487_389) and (f4_175629 == n4_175629) and
        (f4_175629 == 413_828_458_373_169_667_113) and (f123_347 == 65) and (f123_22 == 5_272) and
        (sb20 == 96_577) and (sncb == 71_227) and (p4_ok == 16) and batch.ok;

    var buf: [512]u8 = undefined;
    const msg = try std.fmt.bufPrint(
        &buf,
        "{{\"engine\":\"zig-0.17\",\"all_ok\":{},\"f4_21\":{d},\"f4_43\":{d},\"f4_175629\":{d},\"f123_347\":{d},\"f123_22\":{d},\"sample_b20\":{d},\"sample_ncb\":{d},\"pillar4_primes_verified\":{d},\"batch1000_digest\":\"{x:0>16}\"}}\n",
        .{ all_ok, f4_21, f4_43, f4_175629, f123_347, f123_22, sb20, sncb, p4_ok, batch.digest },
    );
    std.debug.assert(all_ok);
    var out_buf: [512]u8 = undefined;
    var w = std.Io.File.stdout().writer(init.io, &out_buf);
    try w.interface.writeAll(msg);
    try w.interface.flush();
}

test "exact pillar I and IV parity" {
    try std.testing.expectEqual(@as(u128, 85_785), f4Auto(21, 21, 21, 21));
    try std.testing.expectEqual(@as(u128, 85_785), n4Rec(21));
    try std.testing.expectEqual(@as(u128, 1_487_389), f4Auto(43, 43, 43, 43));
    try std.testing.expectEqual(@as(u128, 1_487_389), n4Rec(43));
    try std.testing.expectEqual(@as(u128, 413_828_458_373_169_667_113), f4Auto(175629, 175629, 175629, 175629));
    try std.testing.expectEqual(@as(u128, 65), f123Auto(3, 4, 7));
    try std.testing.expectEqual(@as(u128, 5_272), f123Auto(22, 22, 22));
    try std.testing.expectEqual(@as(u128, 96_577), b20Exact(.{ 13, 19, 23, 29 }, .{ 17, 21, 27, 31 }));
    try std.testing.expectEqual(@as(u128, 71_227), nCbAuto(.{ 13, 19, 23, 29 }, .{ 17, 21, 27, 31 }));
    try std.testing.expect(verifyPillar4Prime(5, 2));
    try std.testing.expect(verifyPillar4Prime(61, 2));
}
