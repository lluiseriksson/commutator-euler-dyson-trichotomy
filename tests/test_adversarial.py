import ast
import json
import math
import os
import sys
from fractions import Fraction
import pytest

BASE_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(BASE_DIR, "python"))
import verify_zero_float as vzf  # noqa: E402


CERT_DIR = os.path.join(BASE_DIR, "certificates")


@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_certificate_exists_and_passes(cid):
    path = os.path.join(CERT_DIR, f"{cid}.json")
    assert os.path.isfile(path), f"Missing {path}"
    with open(path, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    assert data["id"] == cid
    assert data.get("all_passed", data.get("zero_diff_verified")) is True


def test_manifest_sha256_integrity():
    import hashlib
    mpath = os.path.join(CERT_DIR, "MANIFEST.json")
    with open(mpath, "r", encoding="utf-8") as fh:
        man = json.load(fh)
    assert len(man["certificates"]) == 16
    for cid, entry in man["certificates"].items():
        fpath = os.path.join(CERT_DIR, entry["file"])
        with open(fpath, "rb") as fh:
            digest = hashlib.sha256(fh.read()).hexdigest()
        assert digest == entry["sha256"], f"SHA-256 mismatch for {cid}"


def test_verifier_ast_zero_float_strict():
    audit = vzf.ast_audit_self(os.path.join(BASE_DIR, "python", "verify_zero_float.py"))
    assert audit["clean"] is True
    assert audit["float_literals"] == 0
    assert audit["float_calls"] == 0
    assert audit["div_ops"] == 0
    assert audit["pow_ops"] == 0
    assert audit["limit_denom_calls"] == 0


@pytest.mark.parametrize("d,j", [(2, 1), (3, 1), (4, 1), (4, 2), (5, 2), (6, 3), (7, 3), (8, 4), (10, 5), (12, 6), (20, 10)])
def test_euler_monomial_and_selberg_telescope(d, j):
    assert (d + 4) + (d - 2 * j) == 2 * (d + 2 - j)
    prod = Fraction(1, 1)
    for k in range(j):
        prod = prod * Fraction(d - j + k + 2, d - j + k + 3)
    assert prod == Fraction(d + 2 - j, d + 2)


@pytest.mark.parametrize("d", [4, 5, 6, 7, 8, 9, 10])
def test_bidiagonal_rank_nullity_even_and_odd(d):
    for k in range(1, d + 1):
        n_col = k // 2 + 1
        n_row = (k - 1) // 2 + 1
        M = [[Fraction(0, 1) for _ in range(n_col)] for _ in range(n_row)]
        for r in range(n_col):
            if r >= 1:
                M[min(r - 1, k - r)][r] += Fraction(d - r + 1, 1)
            if k - 1 - r >= 0:
                M[min(r, k - 1 - r)][r] += Fraction(d - k + r + 1, 1)
        nullity = n_col - vzf.mat_rank_Q(M)
        assert nullity == (1 if k % 2 == 0 else 0)


@pytest.mark.parametrize("d,r,s", [(4, 2, 2), (5, 2, 2), (5, 2, 3), (6, 3, 3), (7, 3, 3), (7, 3, 4), (8, 4, 4), (9, 4, 4), (10, 5, 5)])
def test_pfaffian_vs_determinant_exact_euler_law(d, r, s):
    pU = vzf.proj_comm_poly_U_Q(d, r, s)
    pO = vzf.proj_comm_poly_O_Q(d, r, s)
    for j in range(1, r + 1):
        assert vzf.fdiv(pO[r - j], pU[r - j]) == Fraction(d + 2 - j, d + 2)


@pytest.mark.parametrize("m,r,s", [(4, 2, 2), (5, 2, 2), (5, 2, 3), (6, 2, 4), (6, 3, 3), (7, 3, 3), (8, 4, 4)])
def test_beta4_pfaffian_unified_dyson_multiplier(m, r, s):
    pU = vzf.proj_comm_poly_U_Q(m, r, s)
    pSp = vzf.proj_comm_poly_Sp_red_Q(m, r, s)
    pred = Fraction(1, 1)
    for j in range(1, r + 1):
        k = j - 1
        pred = pred * Fraction(2 * (m + 1 - k), 2 * (m - k) + 1)
        assert vzf.fdiv(pSp[r - j], pU[r - j]) == pred


@pytest.mark.parametrize("j,d", [(1, 4), (1, 15), (2, 4), (2, 12), (3, 6), (3, 14), (4, 8), (5, 10), (6, 12), (7, 16)])
def test_weyl_koike_terada_dimension_ratio(j, d):
    dimU = Fraction(
        math.factorial(d) * math.factorial(d + 1) * (d - 2 * j + 1),
        vzf.ipow(math.factorial(j), 2) * vzf.ipow(math.factorial(d - j + 1), 2),
    )
    e = lambda kk: Fraction(math.comb(d, kk), 1) if 0 <= kk <= d else Fraction(0, 1)
    dimO = e(j) * (e(j) + e(j - 2)) - (e(j + 1) + e(j - 1)) * e(j - 1)
    assert vzf.fdiv(dimU, dimO) == Fraction((j + 1) * (d + 2 - j), d + 2)


@pytest.mark.parametrize("d", [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])
def test_sturm_real_rootedness_and_euler_derivative_kernels(d):
    m = d // 2
    def aU(j):
        return Fraction(
            vzf.ipow(math.factorial(d), 2) * math.factorial(j) * (d - j + 1),
            vzf.ipow(math.factorial(2 * j), 2) * math.factorial(d - 2 * j) * math.factorial(d - j) * (d + 1),
        )
    pU = [((-1) if ((m - k) & 1) else 1) * aU(m - k) for k in range(m + 1)]
    pO = [((-1) if ((m - k) & 1) else 1) * aU(m - k) * Fraction(d + 2 - (m - k), d + 2) for k in range(m + 1)]
    assert vzf.sturm_positive_real_root_count(pU) == m
    assert vzf.sturm_positive_real_root_count(pO) == m


def test_d4_and_d5_sharp_discriminant_floors():
    assert Fraction(4, 15) * Fraction(4, 15) - 4 * Fraction(1, 60) == Fraction(1, 225)
    assert Fraction(2, 9) * Fraction(2, 9) - 4 * Fraction(1, 90) == Fraction(2, 405)
    assert Fraction(5, 24) * Fraction(5, 24) - 4 * Fraction(25, 2592) == Fraction(25, 5184)
    assert Fraction(5, 28) * Fraction(5, 28) - 4 * Fraction(125, 18144) == Fraction(275, 63504)


def test_s4_threshold_O4_U4_vs_H4():
    with open(os.path.join(CERT_DIR, "C12.json"), "r", encoding="utf-8") as fh:
        c12 = json.load(fh)
    assert Fraction(c12["O4_ratio"]) == Fraction(81, 10) < 9
    assert Fraction(c12["U4_ratio"]) == Fraction(135, 16) < 9
    assert Fraction(c12["H4_ratio"]) == Fraction(27, 2) > 9


def test_symplectic_sp2_shattering_negative_disc():
    with open(os.path.join(CERT_DIR, "C13.json"), "r", encoding="utf-8") as fh:
        c13 = json.load(fh)
    assert Fraction(c13["c2"]) == Fraction(32, 5)
    assert Fraction(c13["c4"]) == Fraction(384, 35)
    assert Fraction(c13["disc"]) == Fraction(-512, 175) < 0


def test_anticommutator_breaks_euler_law():
    with open(os.path.join(CERT_DIR, "C15.json"), "r", encoding="utf-8") as fh:
        c15 = json.load(fh)
    assert c15["distinct_from_euler"] is True
    assert Fraction(c15["ratio_O_to_U"]) != Fraction(5, 6)
