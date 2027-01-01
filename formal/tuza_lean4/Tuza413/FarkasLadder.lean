/-!
# Layer 1: Exact Integer Farkas Certificates, Cluster Summation, Ablations & Primal Witnesses

Pure Lean 4 (zero Mathlib, zero `sorry`, zero global `axiom`, zero `native_decide`).
Every hypothesis from Vuong (`arXiv:2612.12882`) and Song (`hexagon:2612.00916v1`)
is passed explicitly as a `structure` field.

Certified unconditional ladder:
- Theorem 1  (PRIMARY, J-K + D1 + D2 + D3):    `411 * tau + 4 * c_Delta <= 1095 * nu` (`365/137`; `+131*eta` with D4)
- Theorem 1c (Song-Thm-5.1-free, 0 Bell(8)):    `1461 * tau + 15 * c_Delta <= 3895 * nu` (`3895/1461`)
- Theorem 1a (v1.0.0, J-K + D1 + D2):          `155 * tau + 6 * c_Delta <= 413 * nu`  (`413/155`)
- Theorem 1b (Joint-König + D1):               `182 * tau + 7 * c_Delta <= 485 * nu`  (`485/182`)
- Theorem 2  (Joint-König only, Lemma C1):     `317 * tau + 12 * c_Delta <= 845 * nu` (`845/317`)
- Theorem 3  (Separate Model B):               `1147 * tau + 43 * c_Delta <= 3058 * nu` (`3058/1147`)
- Theorem 4  (Separate Pure-König):            `830 * tau + 31 * c_Delta <= 2213 * nu` (`2213/830`)
- Bonus (u = 0, C_reg_b2_tpair + D1 + D2 + D3): `101 * tau + c_Delta <= 269 * nu`     (`269/101`)
- Theorem 5 (eta = 0, all u >= 0, all P0..P2): `101 * tau + c_Delta <= 269 * nu`      (`269/101`)
- Theorem 6 (u = 0, eta = 0, all P0..P2):      `296 * tau + 3 * c_Delta <= 788 * nu`  (`197/74`)
- Theorem 7 (Song P2-regime, eta = 0):         `696 * tau + 7 * c_Delta <= 1852 * nu` (`463/174 < 157/59`)
- Theorem 8 (link-free pure-source, eta = 0):  `200 * tau + c_Delta <= 528 * nu`      (`66/25`)
-/

namespace Tuza413

/-- Baseline extremal state `(O, A, P)` from Vuong (`arXiv:2612.12882`) and Song (`hexagon:2612.00916v1`).
    `c_delta_unit = 1` represents Song's `+1` constant-coloring unit on a nonempty cluster (`k > 0`),
    or `0` for a homogeneous LP ray. -/
structure BaselineState where
  k : Int
  tau : Int
  a : Int
  m : Int
  p : Int
  eta : Int
  c1_pair : Int
  c1_unp : Int
  c2 : Int
  c3 : Int
  u : Int
  u_all : Int
  a1 : Int
  a2 : Int
  p0 : Int
  p1 : Int
  p2 : Int
  s : Int
  h : Int
  y : Int
  lam : Int
  y2 : Int
  y3 : Int
  y4 : Int
  y5 : Int
  b : Int
  j : Int
  fs : Int
  fh : Int
  fpair : Int
  tpair : Int
  b2 : Int
  c_delta_unit : Int
  -- Nonnegativity
  hk : 0 ≤ k
  htau : 0 ≤ tau
  ha : 0 ≤ a
  hm : 0 ≤ m
  hp : 0 ≤ p
  heta : 0 ≤ eta
  hc1_pair : 0 ≤ c1_pair
  hc1_unp : 0 ≤ c1_unp
  hc2 : 0 ≤ c2
  hc3 : 0 ≤ c3
  hu : 0 ≤ u
  hu_all : 0 ≤ u_all
  ha1 : 0 ≤ a1
  ha2 : 0 ≤ a2
  hp0 : 0 ≤ p0
  hp1 : 0 ≤ p1
  hp2 : 0 ≤ p2
  hs : 0 ≤ s
  hh : 0 ≤ h
  hy : 0 ≤ y
  hlam : 0 ≤ lam
  hy2 : 0 ≤ y2
  hy3 : 0 ≤ y3
  hy4 : 0 ≤ y4
  hy5 : 0 ≤ y5
  hb : 0 ≤ b
  hj : 0 ≤ j
  hfs : 0 ≤ fs
  hfh : 0 ≤ fh
  hfpair : 0 ≤ fpair
  htpair : 0 ≤ tpair
  hb2 : 0 ≤ b2
  hc_delta_unit : 0 ≤ c_delta_unit
  -- Eight exact equalities
  eq_k_partition : a + m + eta = k
  eq_root_occupancy_sum : c1_pair + c1_unp + c2 + c3 = k
  eq_blue_edge_balance : c1_pair + c1_unp + 2 * c2 + 3 * c3 + 2 * a + p + 3 * eta = 3 * k
  eq_paired_root_touch_split : c1_pair + u_all - a = 0
  eq_a1_a2_eq_u_all : a1 + a2 - u_all = 0
  eq_residual_partition : p + p0 + p1 + p2 - m = 0
  eq_wing_hit_balance : a1 + 2 * a2 - u - p1 - 2 * p2 = 0
  eq_greedy_group_partition : lam + y2 + y3 + y4 + y5 - y = 0
  -- Domain inequalities (NOTE: `y <= fs` is strictly excluded; only `lam <= fs` is used)
  ub_s_h_le_p : s + h ≤ p
  ub_b_le_lam : b ≤ lam
  ub_j_le_b : j ≤ b
  ub_group_size_sum_le_s : lam + 2 * y2 + 3 * y3 + 4 * y4 + 5 * y5 ≤ s
  ub_y_le_s : y ≤ s
  ub_u_le_p : u ≤ p
  ub_O_prime_flip : u + p2 ≤ u_all
  ub_p2_minus_u_le_3b2 : p2 - u ≤ 3 * b2
  ub_two_b2_le_a_minus_u : 2 * b2 + u ≤ a
  ub_b2_le_p2 : b2 ≤ p2
  ub_fs_le_s : fs ≤ s
  ub_fh_le_h : fh ≤ h
  ub_lam_le_fs : lam ≤ fs
  ub_fpair_le_c1_pair : fpair ≤ c1_pair
  ub_fpair_le_fs_fh : fpair ≤ fs + fh
  ub_tpair_ge_fpair_minus_u : fpair - u - tpair ≤ 0
  ub_tpair_le_fpair : tpair ≤ fpair
  ub_tpair_le_c1_pair : tpair ≤ c1_pair
  -- Unmerged Vuong-Song cover inequalities
  ub_C_res : tau + p + 3 * eta - h - y ≤ 3 * k
  ub_C_res_star_2fs3fh : tau + p + 3 * eta - 2 * fs - 3 * fh ≤ 3 * k
  ub_C_res_star_h2fs : tau + p + 3 * eta - h - 2 * fs ≤ 3 * k
  ub_C_reg_b2 : tau + a + u + b2 ≤ 3 * k
  ub_C_reg_tpair : tau + a + u + tpair ≤ 3 * k
  ub_C_page : tau + lam + h + b + 3 * eta - j ≤ 3 * k
  ub_C_mark : tau + 2 * a + p + j + c3 - 6 * eta ≤ 4 * k
  ub_C_mark_ppp : tau - 9 * eta + c1_pair + fs + fh - fpair ≤ 3 * k

/-- Joint-König hypothesis (Theorem C1): `H_all = (L_∂, R_∂)` with matching `M_all` of size `mu`.
    Uses Song Proposition 3.2 verbatim (`8 * tau + 1 ≤ W`, represented by `+ s.c_delta_unit`). -/
structure JointKonigHyp (s : BaselineState) where
  mu : Int
  hmu : 0 ≤ mu
  ub_C_col_joint :
    8 * s.tau + s.c_delta_unit + 8 * s.h + 9 * s.y + s.y2
      - 12 * s.a - 12 * s.p - 4 * mu - 4 * s.u - s.lam - s.b - 2 * s.j ≤ 12 * s.k
  ub_C_reg_joint : s.tau + s.a + s.u + mu ≤ 3 * s.k

/-- Lemma D1 hypothesis: `p_2 <= b_2 + a_2`. -/
structure LemmaD1Hyp (s : BaselineState) where
  ub_p2_le_b2_plus_a2 : s.p2 ≤ s.b2 + s.a2

/-- Lemma D2 hypothesis: hinge multiplicity slack `D_hinge` and paired-root tetrahedral marks `U_pair`. -/
structure LemmaD2Hyp (s : BaselineState) where
  j_pair : Int
  b_pair : Int
  D_hinge : Int
  hj_pair : 0 ≤ j_pair
  hb_pair : 0 ≤ b_pair
  hD_hinge : 0 ≤ D_hinge
  ub_j_pair_le_j : j_pair ≤ s.j
  ub_b_pair_le_b : b_pair ≤ s.b
  ub_b_pair_le_fpair : b_pair ≤ s.fpair
  ub_b_pair_ge_fpair_minus_nonL : s.fpair - s.fs + s.b - s.fh - b_pair ≤ 0
  ub_b_pair_le_2jpair_plus_D : b_pair - 2 * j_pair - D_hinge ≤ 0
  ub_D_hinge_le_b_minus_j : D_hinge - s.b + s.j ≤ 0
  ub_C_mark_ppp_U :
    s.tau - 9 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair + j_pair ≤ 3 * s.k

/-- Joint-König coloring cover sharpened with Lemma D2(1)'s `D_hinge` slack (`8 * tau + 1 ≤ W`). -/
structure JointKonigD2ColHyp (s : BaselineState) (jk : JointKonigHyp s) (d2 : LemmaD2Hyp s) where
  ub_C_col_joint_Dhinge :
    8 * s.tau + s.c_delta_unit + 8 * s.h + 9 * s.y + s.y2 + d2.D_hinge
      - 12 * s.a - 12 * s.p - 4 * jk.mu - 4 * s.u - s.lam - s.b - 2 * s.j ≤ 12 * s.k

/-- Joint-König + Lemma D2 + Lemma D3 exact weight-32 coloring cover (`32 * tau + 1 ≤ W_32`). -/
structure JointKonigD3ColHyp (s : BaselineState) (jk : JointKonigHyp s) (d2 : LemmaD2Hyp s) where
  j1 : Int
  j2 : Int
  j3p : Int
  hj1 : 0 ≤ j1
  hj2 : 0 ≤ j2
  hj3p : 0 ≤ j3p
  eq_j_split : j1 + j2 + j3p - s.j = 0
  eq_b_split : j1 + 2 * j2 + 2 * j3p + d2.D_hinge - s.b = 0
  ub_j3p_le_D : j3p - d2.D_hinge ≤ 0
  ub_C_col_joint_D3 :
    32 * s.tau + s.c_delta_unit + 32 * s.h + 36 * s.y + 4 * s.y2 + 4 * d2.D_hinge + j2
      - 48 * s.a - 48 * s.p - 16 * jk.mu - 16 * s.u - 4 * s.lam - 4 * s.b - 8 * s.j ≤ 48 * s.k

/-! ## Theorem 1 (PRIMARY v1.1.0, Joint-König + D1 + D2 + D3): `411 * tau + 4 * c_Delta <= 1095 * nu` (`365/137`) -/

theorem thm0_primary_365_137_exact_slacks
    (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (d3 : JointKonigD3ColHyp s jk d2) :
    411 * s.tau + 4 * s.c_delta_unit + 89 * s.eta + 25 * s.y2 + 9 * s.y3
      + 9 * s.y4 + 9 * s.y5 + 43 * s.c3 + 11 * s.p0 + 6 * d3.j3p ≤ 1095 * s.k := by
  have hc1 : 135 * (s.tau + s.p + 3 * s.eta - s.h - s.y)
      + 3 * (s.tau + s.p + 3 * s.eta - 2 * s.fs - 3 * s.fh)
      ≤ 138 * (3 * s.k) := by
    have := s.ub_C_res; have := s.ub_C_res_star_2fs3fh; omega
  have hc2 : 4 * (32 * s.tau + s.c_delta_unit + 32 * s.h + 36 * s.y + 4 * s.y2 + 4 * d2.D_hinge + d3.j2
        - 48 * s.a - 48 * s.p - 16 * jk.mu - 16 * s.u - 4 * s.lam - 4 * s.b - 8 * s.j)
      + 64 * (s.tau + s.a + s.u + jk.mu)
      ≤ 4 * (48 * s.k) + 64 * (3 * s.k) := by
    have := d3.ub_C_col_joint_D3; have := jk.ub_C_reg_joint; omega
  have hc3 : 11 * (s.tau + s.a + s.u + s.b2)
      + 9 * (s.tau + s.a + s.u + s.tpair)
      + 7 * (s.tau + s.lam + s.h + s.b + 3 * s.eta - s.j)
      ≤ 27 * (3 * s.k) := by
    have := s.ub_C_reg_b2; have := s.ub_C_reg_tpair; have := s.ub_C_page; omega
  have hc4 : 43 * (s.tau + 2 * s.a + s.p + s.j + s.c3 - 6 * s.eta)
      + 7 * (s.tau - 9 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair)
      + 4 * (s.tau - 9 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair + d2.j_pair)
      ≤ 43 * (4 * s.k) + 11 * (3 * s.k) := by
    have := s.ub_C_mark; have := s.ub_C_mark_ppp; have := d2.ub_C_mark_ppp_U; omega
  have hc5 : 11 * (s.p2 - s.b2 - s.a2)
      + 2 * (s.fpair - s.fs + s.b - s.fh - d2.b_pair)
      + 2 * (d2.b_pair - 2 * d2.j_pair - d2.D_hinge)
      + 3 * (s.b - s.lam) + 3 * (s.lam - s.fs)
      + 9 * (s.fpair - s.u - s.tpair) + 10 * (d3.j3p - d2.D_hinge) ≤ 0 := by
    have := d1.ub_p2_le_b2_plus_a2
    have := d2.ub_b_pair_ge_fpair_minus_nonL
    have := d2.ub_b_pair_le_2jpair_plus_D
    have := s.ub_b_le_lam; have := s.ub_lam_le_fs
    have := s.ub_tpair_ge_fpair_minus_u; have := d3.ub_j3p_le_D
    omega
  have heq : 11 * (s.a + s.m + s.eta - s.k)
      - 11 * (s.c1_pair + s.u_all - s.a)
      - 11 * (s.a1 + s.a2 - s.u_all)
      + 11 * (s.p + s.p0 + s.p1 + s.p2 - s.m)
      + 11 * (s.a1 + 2 * s.a2 - s.u - s.p1 - 2 * s.p2)
      + 9 * (s.lam + s.y2 + s.y3 + s.y4 + s.y5 - s.y)
      + 4 * (d3.j1 + d3.j2 + d3.j3p - s.j)
      - 4 * (d3.j1 + 2 * d3.j2 + 2 * d3.j3p + d2.D_hinge - s.b) = 0 := by
    have := s.eq_k_partition; have := s.eq_paired_root_touch_split
    have := s.eq_a1_a2_eq_u_all; have := s.eq_residual_partition
    have := s.eq_wing_hit_balance; have := s.eq_greedy_group_partition
    have := d3.eq_j_split; have := d3.eq_b_split
    omega
  omega

/-- Primary Theorem 1 (`v1.1.0`): `411 * tau + 4 * c_Delta <= 1095 * nu` (`365/137`, gap `1/411`). -/
theorem thm0_primary_365_137
    (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (d3 : JointKonigD3ColHyp s jk d2) :
    411 * s.tau + 4 * s.c_delta_unit ≤ 1095 * s.k := by
  have h := thm0_primary_365_137_exact_slacks s jk d1 d2 d3
  have _ := s.hc_delta_unit; have _ := s.heta; have _ := s.hy2; have _ := s.hy3
  have _ := s.hy4; have _ := s.hy5; have _ := s.hc3; have _ := s.hp0; have _ := d3.hj3p
  omega

theorem gap_365_137_strictly_below_8_3 : 3 * 365 = 8 * 137 - 1 := by omega

/-! ## Theorem 1c (Song-Thm-5.1-Free, zero Bell(8) six-face dependency): `1461 * tau + 15 * c_Delta <= 3895 * nu` (`3895/1461`) -/

/-- Dedicated state omitting **all** Song Theorem 5.1 / `b2` / `C_reg_b2` / `C_reg_b2_tpair` /
    `C_res_star_h2fs` / `C_mark_ppp_U` hypotheses. Uses only Vuong (`arXiv:2612.12882`),
    Song's elementary Section 5.2 covers (`C_res_star_2fs3fh`, `C_reg_tpair`, `C_mark_ppp`),
    Joint-König (Theorem C1), Lemma D2(1) hinge slack, and Lemma D3 (`15/32` hinge weight). -/
structure PureVuongSong52State where
  k : Int
  tau : Int
  a : Int
  m : Int
  p : Int
  eta : Int
  c1_pair : Int
  c3 : Int
  u : Int
  u_all : Int
  a1 : Int
  a2 : Int
  p0 : Int
  p1 : Int
  p2 : Int
  h : Int
  y : Int
  lam : Int
  y2 : Int
  y3 : Int
  y4 : Int
  y5 : Int
  b : Int
  j : Int
  fs : Int
  fh : Int
  fpair : Int
  tpair : Int
  mu : Int
  D_hinge : Int
  j1 : Int
  j2 : Int
  j3p : Int
  c_delta_unit : Int
  hk : 0 ≤ k
  htau : 0 ≤ tau
  ha : 0 ≤ a
  hm : 0 ≤ m
  hp : 0 ≤ p
  heta : 0 ≤ eta
  hc1_pair : 0 ≤ c1_pair
  hc3 : 0 ≤ c3
  hu : 0 ≤ u
  hu_all : 0 ≤ u_all
  ha1 : 0 ≤ a1
  ha2 : 0 ≤ a2
  hp0 : 0 ≤ p0
  hp1 : 0 ≤ p1
  hp2 : 0 ≤ p2
  hh : 0 ≤ h
  hy : 0 ≤ y
  hlam : 0 ≤ lam
  hy2 : 0 ≤ y2
  hy3 : 0 ≤ y3
  hy4 : 0 ≤ y4
  hy5 : 0 ≤ y5
  hb : 0 ≤ b
  hj : 0 ≤ j
  hfs : 0 ≤ fs
  hfh : 0 ≤ fh
  hfpair : 0 ≤ fpair
  htpair : 0 ≤ tpair
  hmu : 0 ≤ mu
  hD_hinge : 0 ≤ D_hinge
  hj1 : 0 ≤ j1
  hj2 : 0 ≤ j2
  hj3p : 0 ≤ j3p
  hc_delta_unit : 0 ≤ c_delta_unit
  eq_k_partition : a + m + eta = k
  eq_paired_root_touch_split : c1_pair + u_all - a = 0
  eq_a1_a2_eq_u_all : a1 + a2 - u_all = 0
  eq_residual_partition : p + p0 + p1 + p2 - m = 0
  eq_wing_hit_balance : a1 + 2 * a2 - u - p1 - 2 * p2 = 0
  eq_greedy_group_partition : lam + y2 + y3 + y4 + y5 - y = 0
  eq_j_split : j1 + j2 + j3p - j = 0
  eq_b_split : j1 + 2 * j2 + 2 * j3p + D_hinge - b = 0
  ub_b_le_lam : b ≤ lam
  ub_lam_le_fs : lam ≤ fs
  ub_tpair_ge_fpair_minus_u : fpair - u - tpair ≤ 0
  ub_C_res : tau + p + 3 * eta - h - y ≤ 3 * k
  ub_C_res_star_2fs3fh : tau + p + 3 * eta - 2 * fs - 3 * fh ≤ 3 * k
  ub_C_col_joint_D3 :
    32 * tau + c_delta_unit + 32 * h + 36 * y + 4 * y2 + 4 * D_hinge + j2
      - 48 * a - 48 * p - 16 * mu - 16 * u - 4 * lam - 4 * b - 8 * j ≤ 48 * k
  ub_C_reg_joint : tau + a + u + mu ≤ 3 * k
  ub_C_reg_tpair : tau + a + u + tpair ≤ 3 * k
  ub_C_page : tau + lam + h + b + 3 * eta - j ≤ 3 * k
  ub_C_mark : tau + 2 * a + p + j + c3 - 6 * eta ≤ 4 * k
  ub_C_mark_ppp : tau - 9 * eta + c1_pair + fs + fh - fpair ≤ 3 * k
  ub_j3p_le_D : j3p - D_hinge ≤ 0

theorem thm_no_song_thm51_3895_1461_exact_slacks (s : PureVuongSong52State) :
    1461 * s.tau + 15 * s.c_delta_unit + 167 * s.eta + 115 * s.y2 + 55 * s.y3
      + 55 * s.y4 + 55 * s.y5 + 200 * s.c3 + 7 * s.fh + 16 * s.mu
      + 32 * s.p0 + 16 * s.p1 + 16 * s.a2 + 30 * s.j1 ≤ 3895 * s.k := by
  have hc1 : 485 * (s.tau + s.p + 3 * s.eta - s.h - s.y)
      + 3 * (s.tau + s.p + 3 * s.eta - 2 * s.fs - 3 * s.fh)
      ≤ 488 * (3 * s.k) := by
    have := s.ub_C_res; have := s.ub_C_res_star_2fs3fh; omega
  have hc2 : 15 * (32 * s.tau + s.c_delta_unit + 32 * s.h + 36 * s.y + 4 * s.y2
        + 4 * s.D_hinge + s.j2 - 48 * s.a - 48 * s.p - 16 * s.mu - 16 * s.u
        - 4 * s.lam - 4 * s.b - 8 * s.j)
      + 256 * (s.tau + s.a + s.u + s.mu)
      ≤ 15 * (48 * s.k) + 256 * (3 * s.k) := by
    have := s.ub_C_col_joint_D3; have := s.ub_C_reg_joint; omega
  have hc3 : 16 * (s.tau + s.a + s.u + s.tpair)
      + 5 * (s.tau + s.lam + s.h + s.b + 3 * s.eta - s.j)
      ≤ 21 * (3 * s.k) := by
    have := s.ub_C_reg_tpair; have := s.ub_C_page; omega
  have hc4 : 200 * (s.tau + 2 * s.a + s.p + s.j + s.c3 - 6 * s.eta)
      + 16 * (s.tau - 9 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair)
      ≤ 200 * (4 * s.k) + 16 * (3 * s.k) := by
    have := s.ub_C_mark; have := s.ub_C_mark_ppp; omega
  have hc5 : 10 * (s.b - s.lam) + 10 * (s.lam - s.fs)
      + 16 * (s.fpair - s.u - s.tpair) + 15 * (s.j3p - s.D_hinge) ≤ 0 := by
    have := s.ub_b_le_lam; have := s.ub_lam_le_fs
    have := s.ub_tpair_ge_fpair_minus_u; have := s.ub_j3p_le_D; omega
  have heq : 32 * (s.a + s.m + s.eta - s.k)
      - 16 * (s.c1_pair + s.u_all - s.a)
      - 16 * (s.a1 + s.a2 - s.u_all)
      + 32 * (s.p + s.p0 + s.p1 + s.p2 - s.m)
      + 16 * (s.a1 + 2 * s.a2 - s.u - s.p1 - 2 * s.p2)
      + 55 * (s.lam + s.y2 + s.y3 + s.y4 + s.y5 - s.y)
      + 75 * (s.j1 + s.j2 + s.j3p - s.j)
      - 45 * (s.j1 + 2 * s.j2 + 2 * s.j3p + s.D_hinge - s.b) = 0 := by
    have := s.eq_k_partition; have := s.eq_paired_root_touch_split
    have := s.eq_a1_a2_eq_u_all; have := s.eq_residual_partition
    have := s.eq_wing_hit_balance; have := s.eq_greedy_group_partition
    have := s.eq_j_split; have := s.eq_b_split; omega
  omega

/-- Unconditional Song-Thm-5.1-free bound: `1461 * tau + 15 * c_Delta <= 3895 * nu` (`3895/1461`,
    gap `1/1461`), with **zero** Bell(8) six-face topology dependency. -/
theorem thm_no_song_thm51_3895_1461 (s : PureVuongSong52State) :
    1461 * s.tau + 15 * s.c_delta_unit ≤ 3895 * s.k := by
  have h := thm_no_song_thm51_3895_1461_exact_slacks s
  have _ := s.hc_delta_unit; have _ := s.heta; have _ := s.hy2; have _ := s.hy3
  have _ := s.hy4; have _ := s.hy5; have _ := s.hc3; have _ := s.hfh; have _ := s.hmu
  have _ := s.hp0; have _ := s.hp1; have _ := s.ha2; have _ := s.hj1
  omega

theorem gap_3895_1461_strictly_below_8_3 : 3 * 3895 + 3 = 8 * 1461 := by omega

/-! ## Theorem 1a (`v1.0.0`, zero new coloring rules): `155 * tau + 6 * c_Delta <= 413 * nu` (`413/155`) -/

theorem thm1_main_exact_slacks
    (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (col : JointKonigD2ColHyp s jk d2) :
    155 * s.tau + 6 * s.c_delta_unit + 35 * s.eta + 9 * s.y2 + 3 * s.y3
      + 3 * s.y4 + 3 * s.y5 + 15 * s.c3 + 5 * s.p0 + 4 * d2.D_hinge ≤ 413 * s.k := by
  have _h1 := s.ub_C_res
  have _h2 := s.ub_C_res_star_2fs3fh
  have _h3 := col.ub_C_col_joint_Dhinge
  have _h4 := jk.ub_C_reg_joint
  have _h5 := s.ub_C_reg_b2
  have _h6 := s.ub_C_reg_tpair
  have _h7 := s.ub_C_page
  have _h8 := s.ub_C_mark
  have _h9 := s.ub_C_mark_ppp
  have _h10 := d2.ub_C_mark_ppp_U
  have _h11 := d1.ub_p2_le_b2_plus_a2
  have _h12 := d2.ub_b_pair_ge_fpair_minus_nonL
  have _h13 := d2.ub_b_pair_le_2jpair_plus_D
  have _h14 := s.ub_b_le_lam
  have _h15 := s.ub_lam_le_fs
  have _h16 := s.ub_tpair_ge_fpair_minus_u
  have _e1 := s.eq_k_partition
  have _e2 := s.eq_paired_root_touch_split
  have _e3 := s.eq_a1_a2_eq_u_all
  have _e4 := s.eq_residual_partition
  have _e5 := s.eq_wing_hit_balance
  have _e6 := s.eq_greedy_group_partition
  omega

/-- Single-cluster strengthening with Song's exact `+m_col = +6` unit
    (retaining `6` copies of `C_col`, where each copy supplies `+1 * c_delta_unit`). -/
theorem thm1_main_413_155
    (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (col : JointKonigD2ColHyp s jk d2) :
    155 * s.tau + 6 * s.c_delta_unit ≤ 413 * s.k := by
  have h := thm1_main_exact_slacks s jk d1 d2 col
  have _ := s.hc_delta_unit; have _ := s.heta; have _ := s.hy2; have _ := s.hy3
  have _ := s.hy4; have _ := s.hy5; have _ := s.hc3; have _ := s.hp0; have _ := d2.hD_hinge
  omega

theorem gap_413_155_strictly_below_8_3 : 3 * 413 = 8 * 155 - 1 := by omega

/-! ## Theorem 1b: Joint-König + Lemma D1 only (`485/182`) -/

theorem thm1b_exact_slacks
    (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) :
    182 * s.tau + 7 * s.c_delta_unit + 47 * s.eta + 10 * s.y2 + 3 * s.y3
      + 3 * s.y4 + 3 * s.y5 + 18 * s.c3 + 2 * s.fh + 5 * s.p0 ≤ 485 * s.k := by
  have _h1 := s.ub_C_res
  have _h2 := s.ub_C_res_star_2fs3fh
  have _h3 := jk.ub_C_col_joint
  have _h4 := jk.ub_C_reg_joint
  have _h5 := s.ub_C_reg_b2
  have _h6 := s.ub_C_reg_tpair
  have _h7 := s.ub_C_page
  have _h8 := s.ub_C_mark
  have _h9 := s.ub_C_mark_ppp
  have _h10 := d1.ub_p2_le_b2_plus_a2
  have _h11 := s.ub_b_le_lam
  have _h12 := s.ub_lam_le_fs
  have _h13 := s.ub_tpair_ge_fpair_minus_u
  have _e1 := s.eq_k_partition
  have _e2 := s.eq_paired_root_touch_split
  have _e3 := s.eq_a1_a2_eq_u_all
  have _e4 := s.eq_residual_partition
  have _e5 := s.eq_wing_hit_balance
  have _e6 := s.eq_greedy_group_partition
  omega

theorem thm1b_485_182 (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) :
    182 * s.tau + 7 * s.c_delta_unit ≤ 485 * s.k := by
  have h := thm1b_exact_slacks s jk d1
  have _ := s.hc_delta_unit; have _ := s.heta; have _ := s.hy2; have _ := s.hy3
  have _ := s.hy4; have _ := s.hy5; have _ := s.hc3; have _ := s.hfh; have _ := s.hp0
  omega

theorem gap_485_182_strictly_below_8_3 : 3 * 485 = 8 * 182 - 1 := by omega

/-! ## Theorem 2: Joint-König only, Lemma C1 (`845/317`) -/

theorem thm2_exact_slacks (s : BaselineState) (jk : JointKonigHyp s) :
    317 * s.tau + 12 * s.c_delta_unit + 107 * s.eta + 5 * s.u + 15 * s.y2
      + 3 * s.y3 + 3 * s.y4 + 3 * s.y5 + 33 * s.c3 + 2 * s.fh + 5 * s.p0 + 5 * s.a2
      ≤ 845 * s.k := by
  have _h1 := s.ub_C_res
  have _h2 := s.ub_C_res_star_2fs3fh
  have _h3 := jk.ub_C_col_joint
  have _h4 := jk.ub_C_reg_joint
  have _h5 := s.ub_C_reg_b2
  have _h6 := s.ub_C_reg_tpair
  have _h7 := s.ub_C_page
  have _h8 := s.ub_C_mark
  have _h9 := s.ub_C_mark_ppp
  have _h10 := s.ub_p2_minus_u_le_3b2
  have _h11 := s.ub_b_le_lam
  have _h12 := s.ub_lam_le_fs
  have _h13 := s.ub_tpair_ge_fpair_minus_u
  have _e1 := s.eq_k_partition
  have _e2 := s.eq_paired_root_touch_split
  have _e3 := s.eq_a1_a2_eq_u_all
  have _e4 := s.eq_residual_partition
  have _e5 := s.eq_wing_hit_balance
  have _e6 := s.eq_greedy_group_partition
  omega

theorem thm2_845_317 (s : BaselineState) (jk : JointKonigHyp s) :
    317 * s.tau + 12 * s.c_delta_unit ≤ 845 * s.k := by
  have h := thm2_exact_slacks s jk
  have _ := s.hc_delta_unit; have _ := s.heta; have _ := s.hu; have _ := s.hy2
  have _ := s.hy3; have _ := s.hy4; have _ := s.hy5; have _ := s.hc3
  have _ := s.hfh; have _ := s.hp0; have _ := s.ha2
  omega

theorem gap_845_317_strictly_below_8_3 : 3 * 845 = 8 * 317 - 1 := by omega

/-! ## Theorem 3 (Fallback): Separate Model B (`3058/1147`) -/

structure SeparateModelBHyp (s : BaselineState) where
  mu : Int
  mu_B : Int
  m1 : Int
  m2 : Int
  m3 : Int
  hmu : 0 ≤ mu
  hmu_B : 0 ≤ mu_B
  hm1 : 0 ≤ m1
  hm2 : 0 ≤ m2
  hm3 : 0 ≤ m3
  eq_muB_split : m1 + m2 + m3 - mu_B = 0
  ub_uB_count : m1 + 2 * m2 + 3 * m3 ≤ s.u
  ub_muB_le_s : mu_B ≤ s.s
  ub_C_col_refined :
    8 * s.tau + s.c_delta_unit + 8 * s.h + 9 * s.y + s.y2
      - 12 * s.a - 12 * s.p - 4 * mu - 4 * s.u - s.lam - s.b - 2 * s.j
      - 2 * m1 - 3 * m2 - 4 * m3 ≤ 12 * s.k
  ub_C_reg_mu : s.tau + s.a + s.u + mu ≤ 3 * s.k
  ub_C_reg_muB : s.tau + s.a + s.u + mu_B ≤ 3 * s.k

theorem thm3_exact_slacks (s : BaselineState) (mb : SeparateModelBHyp s) :
    1147 * s.tau + 43 * s.c_delta_unit + 442 * s.eta + 49 * s.y2
      + 6 * s.y3 + 6 * s.y4 + 6 * s.y5 + 123 * s.c3 + 4 * s.fh
      + 10 * s.p0 + 10 * s.a2 + 5 * mb.m2 + 10 * mb.m3 ≤ 3058 * s.k := by
  have _h1 := s.ub_C_res
  have _h2 := s.ub_C_res_star_2fs3fh
  have _h3 := mb.ub_C_col_refined
  have _h4 := mb.ub_C_reg_mu
  have _h5 := mb.ub_C_reg_muB
  have _h6 := s.ub_C_reg_b2
  have _h7 := s.ub_C_reg_tpair
  have _h8 := s.ub_C_page
  have _h9 := s.ub_C_mark
  have _h10 := s.ub_C_mark_ppp
  have _h11 := s.ub_p2_minus_u_le_3b2
  have _h12 := s.ub_b_le_lam
  have _h13 := s.ub_lam_le_fs
  have _h14 := s.ub_tpair_ge_fpair_minus_u
  have _h15 := mb.ub_uB_count
  have _e1 := s.eq_k_partition
  have _e2 := s.eq_paired_root_touch_split
  have _e3 := s.eq_a1_a2_eq_u_all
  have _e4 := s.eq_residual_partition
  have _e5 := s.eq_wing_hit_balance
  have _e6 := s.eq_greedy_group_partition
  have _e7 := mb.eq_muB_split
  omega

theorem thm3_3058_1147 (s : BaselineState) (mb : SeparateModelBHyp s) :
    1147 * s.tau + 43 * s.c_delta_unit ≤ 3058 * s.k := by
  have h := thm3_exact_slacks s mb
  have _ := s.hc_delta_unit; have _ := s.heta; have _ := s.hy2; have _ := s.hy3
  have _ := s.hy4; have _ := s.hy5; have _ := s.hc3; have _ := s.hfh
  have _ := s.hp0; have _ := s.ha2; have _ := mb.hm2; have _ := mb.hm3
  omega

theorem gap_3058_1147_strictly_below_8_3 : 3 * 3058 = 8 * 1147 - 2 := by omega

/-! ## Theorem 4 (Fallback): Separate Pure-König (`2213/830`, zero new rules) -/

structure SeparatePureKonigHyp (s : BaselineState) where
  mu : Int
  mu_B : Int
  hmu : 0 ≤ mu
  hmu_B : 0 ≤ mu_B
  ub_muB_le_u : mu_B ≤ s.u
  ub_muB_le_s : mu_B ≤ s.s
  ub_C_col_baseline :
    8 * s.tau + s.c_delta_unit + 8 * s.h + 9 * s.y + s.y2
      - 12 * s.a - 12 * s.p - 4 * mu - 6 * s.u - s.lam - s.b - 2 * s.j ≤ 12 * s.k
  ub_C_col_konig :
    8 * s.tau + s.c_delta_unit + 8 * s.h + 9 * s.y + s.y2
      - 12 * s.a - 12 * s.p - 4 * mu - 4 * s.u - s.lam - s.b - 2 * s.j - 4 * mu_B ≤ 12 * s.k
  ub_C_reg_mu : s.tau + s.a + s.u + mu ≤ 3 * s.k
  ub_C_reg_muB : s.tau + s.a + s.u + mu_B ≤ 3 * s.k

theorem thm4_exact_slacks (s : BaselineState) (pk : SeparatePureKonigHyp s) :
    1660 * s.tau + 62 * s.c_delta_unit + 670 * s.eta + 68 * s.y2
      + 6 * s.y3 + 6 * s.y4 + 6 * s.y5 + 180 * s.c3 + 4 * s.fh
      + 10 * s.p0 + 10 * s.a2 ≤ 4426 * s.k := by
  have _h1 := s.ub_C_res
  have _h2 := s.ub_C_res_star_2fs3fh
  have _h3 := pk.ub_C_col_baseline
  have _h4 := pk.ub_C_col_konig
  have _h5 := pk.ub_C_reg_mu
  have _h6 := pk.ub_C_reg_muB
  have _h7 := s.ub_C_reg_b2
  have _h8 := s.ub_C_reg_tpair
  have _h9 := s.ub_C_page
  have _h10 := s.ub_C_mark
  have _h11 := s.ub_C_mark_ppp
  have _h12 := s.ub_p2_minus_u_le_3b2
  have _h13 := s.ub_b_le_lam
  have _h14 := s.ub_lam_le_fs
  have _h15 := s.ub_tpair_ge_fpair_minus_u
  have _e1 := s.eq_k_partition
  have _e2 := s.eq_paired_root_touch_split
  have _e3 := s.eq_a1_a2_eq_u_all
  have _e4 := s.eq_residual_partition
  have _e5 := s.eq_wing_hit_balance
  have _e6 := s.eq_greedy_group_partition
  omega

theorem thm4_2213_830 (s : BaselineState) (pk : SeparatePureKonigHyp s) :
    830 * s.tau + 31 * s.c_delta_unit ≤ 2213 * s.k := by
  have h := thm4_exact_slacks s pk
  have _ := s.hc_delta_unit; have _ := s.heta; have _ := s.hy2; have _ := s.hy3
  have _ := s.hy4; have _ := s.hy5; have _ := s.hc3; have _ := s.hfh
  have _ := s.hp0; have _ := s.ha2
  omega

theorem gap_2213_830_strictly_below_8_3 : 3 * 2213 = 8 * 830 - 1 := by omega

/-! ## Bonus Corollary (`u = 0` + `C_reg_b2_tpair` + D1 + D2 + D3): `101 * tau + c_Delta <= 269 * nu` -/

theorem bonus_u0_269_101
    (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (d3 : JointKonigD3ColHyp s jk d2)
    (hu0 : s.u = 0)
    (hreg_bt : s.tau + s.a + s.u + s.b2 + s.tpair ≤ 3 * s.k) :
    101 * s.tau + s.c_delta_unit ≤ 269 * s.k := by
  have hc1 : 33 * (s.tau + s.p + 3 * s.eta - s.h - s.y)
      + (s.tau + s.p + 3 * s.eta - 2 * s.fs - 3 * s.fh) ≤ 34 * (3 * s.k) := by
    have := s.ub_C_res; have := s.ub_C_res_star_2fs3fh; omega
  have hc2 : (32 * s.tau + s.c_delta_unit + 32 * s.h + 36 * s.y + 4 * s.y2 + 4 * d2.D_hinge + d3.j2
        - 48 * s.a - 48 * s.p - 16 * jk.mu - 16 * s.u - 4 * s.lam - 4 * s.b - 8 * s.j)
      + 16 * (s.tau + s.a + s.u + jk.mu) ≤ 48 * s.k + 16 * (3 * s.k) := by
    have := d3.ub_C_col_joint_D3; have := jk.ub_C_reg_joint; omega
  have hc3 : (s.tau + s.a + s.u + s.b2)
      + 3 * (s.tau + s.a + s.u + s.b2 + s.tpair)
      + (s.tau + s.lam + s.h + s.b + 3 * s.eta - s.j) ≤ 5 * (3 * s.k) := by
    have := s.ub_C_reg_b2; have := s.ub_C_page; omega
  have hc4 : 10 * (s.tau + 2 * s.a + s.p + s.j + s.c3 - 6 * s.eta)
      + 2 * (s.tau - 9 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair)
      + 2 * (s.tau - 9 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair + d2.j_pair)
      ≤ 10 * (4 * s.k) + 4 * (3 * s.k) := by
    have := s.ub_C_mark; have := s.ub_C_mark_ppp; have := d2.ub_C_mark_ppp_U; omega
  have hc5 : 4 * (s.p2 - s.b2 - s.a2)
      + (s.fpair - s.fs + s.b - s.fh - d2.b_pair)
      + (d2.b_pair - 2 * d2.j_pair - d2.D_hinge)
      + (s.b - s.lam) + (s.lam - s.fs)
      + 3 * (s.fpair - s.u - s.tpair) + 2 * (d3.j3p - d2.D_hinge) ≤ 0 := by
    have := d1.ub_p2_le_b2_plus_a2
    have := d2.ub_b_pair_ge_fpair_minus_nonL
    have := d2.ub_b_pair_le_2jpair_plus_D
    have := s.ub_b_le_lam; have := s.ub_lam_le_fs
    have := s.ub_tpair_ge_fpair_minus_u; have := d3.ub_j3p_le_D
    omega
  have heq : 4 * (s.a + s.m + s.eta - s.k)
      - 4 * (s.c1_pair + s.u_all - s.a)
      - 4 * (s.a1 + s.a2 - s.u_all)
      + 4 * (s.p + s.p0 + s.p1 + s.p2 - s.m)
      + 4 * (s.a1 + 2 * s.a2 - s.u - s.p1 - 2 * s.p2)
      + 3 * (s.lam + s.y2 + s.y3 + s.y4 + s.y5 - s.y)
      + (d3.j1 + d3.j2 + d3.j3p - s.j)
      - (d3.j1 + 2 * d3.j2 + 2 * d3.j3p + d2.D_hinge - s.b)
      + 3 * s.u = 0 := by
    have := s.eq_k_partition; have := s.eq_paired_root_touch_split
    have := s.eq_a1_a2_eq_u_all; have := s.eq_residual_partition
    have := s.eq_wing_hit_balance; have := s.eq_greedy_group_partition
    have := d3.eq_j_split; have := d3.eq_b_split
    omega
  have _ := s.hc_delta_unit; have _ := s.heta; have _ := s.hy2; have _ := s.hy3
  have _ := s.hy4; have _ := s.hy5; have _ := s.hc3; have _ := s.hp0; have _ := d3.hj3p
  omega

theorem gap_269_101_strictly_below_8_3 : 3 * 269 = 8 * 101 - 1 := by omega

/-! ## Theorem 1 + Lemma D4 (3η Triangle-Only Marking): `+131 * eta` deficit slack -/

theorem thm0_primary_365_137_D4_exact_slacks
    (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (d3 : JointKonigD3ColHyp s jk d2)
    (hD4 : s.tau - 3 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair ≤ 3 * s.k) :
    411 * s.tau + 4 * s.c_delta_unit + 131 * s.eta + 25 * s.y2 + 9 * s.y3
      + 9 * s.y4 + 9 * s.y5 + 43 * s.c3 + 11 * s.p0 + 6 * d3.j3p ≤ 1095 * s.k := by
  have hc1 : 135 * (s.tau + s.p + 3 * s.eta - s.h - s.y)
      + 3 * (s.tau + s.p + 3 * s.eta - 2 * s.fs - 3 * s.fh)
      ≤ 138 * (3 * s.k) := by
    have := s.ub_C_res; have := s.ub_C_res_star_2fs3fh; omega
  have hc2 : 4 * (32 * s.tau + s.c_delta_unit + 32 * s.h + 36 * s.y + 4 * s.y2 + 4 * d2.D_hinge + d3.j2
        - 48 * s.a - 48 * s.p - 16 * jk.mu - 16 * s.u - 4 * s.lam - 4 * s.b - 8 * s.j)
      + 64 * (s.tau + s.a + s.u + jk.mu)
      ≤ 4 * (48 * s.k) + 64 * (3 * s.k) := by
    have := d3.ub_C_col_joint_D3; have := jk.ub_C_reg_joint; omega
  have hc3 : 11 * (s.tau + s.a + s.u + s.b2)
      + 9 * (s.tau + s.a + s.u + s.tpair)
      + 7 * (s.tau + s.lam + s.h + s.b + 3 * s.eta - s.j)
      ≤ 27 * (3 * s.k) := by
    have := s.ub_C_reg_b2; have := s.ub_C_reg_tpair; have := s.ub_C_page; omega
  have hc4 : 43 * (s.tau + 2 * s.a + s.p + s.j + s.c3 - 6 * s.eta)
      + 7 * (s.tau - 3 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair)
      + 4 * (s.tau - 9 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair + d2.j_pair)
      ≤ 43 * (4 * s.k) + 11 * (3 * s.k) := by
    have := s.ub_C_mark; have := d2.ub_C_mark_ppp_U; omega
  have hc5 : 11 * (s.p2 - s.b2 - s.a2)
      + 2 * (s.fpair - s.fs + s.b - s.fh - d2.b_pair)
      + 2 * (d2.b_pair - 2 * d2.j_pair - d2.D_hinge)
      + 3 * (s.b - s.lam) + 3 * (s.lam - s.fs)
      + 9 * (s.fpair - s.u - s.tpair) + 10 * (d3.j3p - d2.D_hinge) ≤ 0 := by
    have := d1.ub_p2_le_b2_plus_a2
    have := d2.ub_b_pair_ge_fpair_minus_nonL
    have := d2.ub_b_pair_le_2jpair_plus_D
    have := s.ub_b_le_lam; have := s.ub_lam_le_fs
    have := s.ub_tpair_ge_fpair_minus_u; have := d3.ub_j3p_le_D
    omega
  have heq : 11 * (s.a + s.m + s.eta - s.k)
      - 11 * (s.c1_pair + s.u_all - s.a)
      - 11 * (s.a1 + s.a2 - s.u_all)
      + 11 * (s.p + s.p0 + s.p1 + s.p2 - s.m)
      + 11 * (s.a1 + 2 * s.a2 - s.u - s.p1 - 2 * s.p2)
      + 9 * (s.lam + s.y2 + s.y3 + s.y4 + s.y5 - s.y)
      + 4 * (d3.j1 + d3.j2 + d3.j3p - s.j)
      - 4 * (d3.j1 + 2 * d3.j2 + 2 * d3.j3p + d2.D_hinge - s.b) = 0 := by
    have := s.eq_k_partition; have := s.eq_paired_root_touch_split
    have := s.eq_a1_a2_eq_u_all; have := s.eq_residual_partition
    have := s.eq_wing_hit_balance; have := s.eq_greedy_group_partition
    have := d3.eq_j_split; have := d3.eq_b_split
    omega
  omega

/-! ## Theorem 5 (`η = 0`, ALL `u ≥ 0`, ALL `P₀..P₂`, NO `C_reg_b2_tpair`): `101 * tau + c_Delta <= 269 * nu` -/

theorem thm5_eta0_all_u_269_101
    (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (d3 : JointKonigD3ColHyp s jk d2)
    (h52b : s.fs + s.fh ≤ s.u_all + s.fpair) :
    101 * s.tau + s.c_delta_unit ≤ 269 * s.k := by
  have hc1 : 33 * (s.tau + s.p + 3 * s.eta - s.h - s.y)
      + (s.tau + s.p + 3 * s.eta - 2 * s.fs - 3 * s.fh) ≤ 34 * (3 * s.k) := by
    have := s.ub_C_res; have := s.ub_C_res_star_2fs3fh; omega
  have hc2 : (32 * s.tau + s.c_delta_unit + 32 * s.h + 36 * s.y + 4 * s.y2 + 4 * d2.D_hinge + d3.j2
        - 48 * s.a - 48 * s.p - 16 * jk.mu - 16 * s.u - 4 * s.lam - 4 * s.b - 8 * s.j)
      + 16 * (s.tau + s.a + s.u + jk.mu) ≤ 48 * s.k + 16 * (3 * s.k) := by
    have := d3.ub_C_col_joint_D3; have := jk.ub_C_reg_joint; omega
  have hc3 : 4 * (s.tau + s.a + s.u + s.b2)
      + 4 * (s.tau + s.a + s.u + s.tpair)
      + (s.tau + s.lam + s.h + s.b + 3 * s.eta - s.j) ≤ 9 * (3 * s.k) := by
    have := s.ub_C_reg_b2; have := s.ub_C_reg_tpair; have := s.ub_C_page; omega
  have hc4 : 10 * (s.tau + 2 * s.a + s.p + s.j + s.c3 - 6 * s.eta) ≤ 10 * (4 * s.k) := by
    have := s.ub_C_mark; omega
  have hc5 : 4 * (s.p2 - s.b2 - s.a2)
      + (d2.b_pair - s.fpair)
      + (s.fpair - s.fs + s.b - s.fh - d2.b_pair)
      + (s.b - s.lam) + (s.lam - s.fs)
      + 4 * (s.fpair - s.u - s.tpair)
      + 3 * (d3.j3p - d2.D_hinge)
      + 4 * (s.fs + s.fh - s.u_all - s.fpair) ≤ 0 := by
    have := d1.ub_p2_le_b2_plus_a2
    have := d2.ub_b_pair_le_fpair
    have := d2.ub_b_pair_ge_fpair_minus_nonL
    have := s.ub_b_le_lam; have := s.ub_lam_le_fs
    have := s.ub_tpair_ge_fpair_minus_u; have := d3.ub_j3p_le_D
    omega
  have heq : 4 * (s.a + s.m + s.eta - s.k)
      - 4 * (s.a1 + s.a2 - s.u_all)
      + 4 * (s.p + s.p0 + s.p1 + s.p2 - s.m)
      + 4 * (s.a1 + 2 * s.a2 - s.u - s.p1 - 2 * s.p2)
      + 3 * (s.lam + s.y2 + s.y3 + s.y4 + s.y5 - s.y)
      + (d3.j1 + d3.j2 + d3.j3p - s.j)
      - (d3.j1 + 2 * d3.j2 + 2 * d3.j3p + d2.D_hinge - s.b) = 0 := by
    have := s.eq_k_partition; have := s.eq_a1_a2_eq_u_all
    have := s.eq_residual_partition; have := s.eq_wing_hit_balance
    have := s.eq_greedy_group_partition; have := d3.eq_j_split; have := d3.eq_b_split
    omega
  have _ := s.hc_delta_unit; have _ := s.heta; have _ := s.hy2; have _ := s.hy3
  have _ := s.hy4; have _ := s.hy5; have _ := s.hc3; have _ := s.hp0; have _ := d3.hj3p
  omega

/-! ## Theorem 6 (`u = 0, η = 0`, ALL `P₀..P₂`): `296 * tau + 3 * c_Delta <= 788 * nu` (`197/74`) -/

theorem thm6_u0_eta0_197_74
    (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (d3 : JointKonigD3ColHyp s jk d2)
    (hu0 : s.u = 0)
    (h52b : s.fs + s.fh ≤ s.u_all + s.fpair)
    (hreg_bt : s.tau + s.a + s.u + s.b2 + s.tpair ≤ 3 * s.k) :
    296 * s.tau + 3 * s.c_delta_unit ≤ 788 * s.k := by
  have hc1 : 96 * (s.tau + s.p + 3 * s.eta - s.h - s.y)
      + 4 * (s.tau + s.p + 3 * s.eta - 2 * s.fs - 3 * s.fh) ≤ 100 * (3 * s.k) := by
    have := s.ub_C_res; have := s.ub_C_res_star_2fs3fh; omega
  have hc2 : 3 * (32 * s.tau + s.c_delta_unit + 32 * s.h + 36 * s.y + 4 * s.y2 + 4 * d2.D_hinge + d3.j2
        - 48 * s.a - 48 * s.p - 16 * jk.mu - 16 * s.u - 4 * s.lam - 4 * s.b - 8 * s.j)
      + 48 * (s.tau + s.a + s.u + jk.mu) ≤ 3 * (48 * s.k) + 48 * (3 * s.k) := by
    have := d3.ub_C_col_joint_D3; have := jk.ub_C_reg_joint; omega
  have hc3 : 17 * (s.tau + s.a + s.u + s.b2 + s.tpair) ≤ 17 * (3 * s.k) := by omega
  have hc4 : 27 * (s.tau + 2 * s.a + s.p + s.j + s.c3 - 6 * s.eta)
      + 8 * (s.tau - 9 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair)
      ≤ 27 * (4 * s.k) + 8 * (3 * s.k) := by
    have := s.ub_C_mark; have := s.ub_C_mark_ppp; omega
  have hc5 : 17 * (s.p2 - s.b2 - s.a2)
      + 5 * (d2.b_pair - s.fpair)
      + 5 * (s.fpair - s.fs + s.b - s.fh - d2.b_pair)
      + 4 * (s.b - s.lam) + 4 * (s.lam - s.fs)
      + 17 * (s.fpair - s.u - s.tpair)
      + 9 * (d3.j3p - d2.D_hinge)
      + 9 * (s.fs + s.fh - s.u_all - s.fpair) ≤ 0 := by
    have := d1.ub_p2_le_b2_plus_a2
    have := d2.ub_b_pair_le_fpair
    have := d2.ub_b_pair_ge_fpair_minus_nonL
    have := s.ub_b_le_lam; have := s.ub_lam_le_fs
    have := s.ub_tpair_ge_fpair_minus_u; have := d3.ub_j3p_le_D
    omega
  have heq : 17 * (s.a + s.m + s.eta - s.k)
      - 8 * (s.c1_pair + s.u_all - s.a)
      - 17 * (s.a1 + s.a2 - s.u_all)
      + 17 * (s.p + s.p0 + s.p1 + s.p2 - s.m)
      + 17 * (s.a1 + 2 * s.a2 - s.u - s.p1 - 2 * s.p2)
      + 12 * (s.lam + s.y2 + s.y3 + s.y4 + s.y5 - s.y)
      + 3 * (d3.j1 + d3.j2 + d3.j3p - s.j)
      - 3 * (d3.j1 + 2 * d3.j2 + 2 * d3.j3p + d2.D_hinge - s.b)
      + 17 * s.u = 0 := by
    have := s.eq_k_partition; have := s.eq_paired_root_touch_split
    have := s.eq_a1_a2_eq_u_all; have := s.eq_residual_partition
    have := s.eq_wing_hit_balance; have := s.eq_greedy_group_partition
    have := d3.eq_j_split; have := d3.eq_b_split
    omega
  have _ := s.hc_delta_unit; have _ := s.heta; have _ := s.hy2; have _ := s.hy3
  have _ := s.hy4; have _ := s.hy5; have _ := s.hc3; have _ := s.hp0; have _ := d3.hj3p
  omega

theorem gap_197_74_strictly_below_8_3 : 3 * 197 = 8 * 74 - 1 := by omega

/-! ## Theorem 7 (Song Cor 5.3 P₂-regime, `η = 0`, NO `y ≤ fs`): `696 * tau + 7 * c_Delta <= 1852 * nu` (`463/174 < 157/59`) -/

theorem thm7_song_P2_eta0_463_174
    (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (d3 : JointKonigD3ColHyp s jk d2)
    (hu0 : s.u = 0)
    (huall3b2 : s.u_all ≤ 3 * s.b2)
    (h52b : s.fs + s.fh ≤ s.u_all + s.fpair)
    (hreg_bt : s.tau + s.a + s.u + s.b2 + s.tpair ≤ 3 * s.k) :
    696 * s.tau + 7 * s.c_delta_unit ≤ 1852 * s.k := by
  have hc1 : 224 * (s.tau + s.p + 3 * s.eta - s.h - s.y)
      + 12 * (s.tau + s.p + 3 * s.eta - 2 * s.fs - 3 * s.fh) ≤ 236 * (3 * s.k) := by
    have := s.ub_C_res; have := s.ub_C_res_star_2fs3fh; omega
  have hc2 : 7 * (32 * s.tau + s.c_delta_unit + 32 * s.h + 36 * s.y + 4 * s.y2 + 4 * d2.D_hinge + d3.j2
        - 48 * s.a - 48 * s.p - 16 * jk.mu - 16 * s.u - 4 * s.lam - 4 * s.b - 8 * s.j)
      + 112 * (s.tau + s.a + s.u + jk.mu) ≤ 7 * (48 * s.k) + 112 * (3 * s.k) := by
    have := d3.ub_C_col_joint_D3; have := jk.ub_C_reg_joint; omega
  have hc3 : 61 * (s.tau + s.a + s.u + s.b2 + s.tpair) ≤ 61 * (3 * s.k) := by omega
  have hc4 : 63 * (s.tau + 2 * s.a + s.p + s.j + s.c3 - 6 * s.eta) ≤ 63 * (4 * s.k) := by
    have := s.ub_C_mark; omega
  have hc5 : 37 * (s.p2 - s.b2 - s.a2)
      + 9 * (d2.b_pair - s.fpair)
      + 9 * (s.fpair - s.fs + s.b - s.fh - d2.b_pair)
      + 12 * (s.b - s.lam) + 12 * (s.lam - s.fs)
      + 61 * (s.fpair - s.u - s.tpair)
      + 21 * (d3.j3p - d2.D_hinge)
      + 8 * (s.u_all - 3 * s.b2)
      + 45 * (s.fs + s.fh - s.u_all - s.fpair) ≤ 0 := by
    have := d1.ub_p2_le_b2_plus_a2
    have := d2.ub_b_pair_le_fpair
    have := d2.ub_b_pair_ge_fpair_minus_nonL
    have := s.ub_b_le_lam; have := s.ub_lam_le_fs
    have := s.ub_tpair_ge_fpair_minus_u; have := d3.ub_j3p_le_D
    omega
  have heq : 37 * (s.a + s.m + s.eta - s.k)
      - 37 * (s.a1 + s.a2 - s.u_all)
      + 37 * (s.p + s.p0 + s.p1 + s.p2 - s.m)
      + 37 * (s.a1 + 2 * s.a2 - s.u - s.p1 - 2 * s.p2)
      + 28 * (s.lam + s.y2 + s.y3 + s.y4 + s.y5 - s.y)
      + 7 * (d3.j1 + d3.j2 + d3.j3p - s.j)
      - 7 * (d3.j1 + 2 * d3.j2 + 2 * d3.j3p + d2.D_hinge - s.b)
      + 37 * s.u = 0 := by
    have := s.eq_k_partition; have := s.eq_a1_a2_eq_u_all
    have := s.eq_residual_partition; have := s.eq_wing_hit_balance
    have := s.eq_greedy_group_partition; have := d3.eq_j_split; have := d3.eq_b_split
    omega
  have _ := s.hc_delta_unit; have _ := s.heta; have _ := s.hy2; have _ := s.hy3
  have _ := s.hy4; have _ := s.hy5; have _ := s.hc3; have _ := s.hfpair
  have _ := s.hp0; have _ := d3.hj3p
  omega

theorem gap_463_174_strictly_below_8_3 : 3 * 463 = 8 * 174 - 3 := by omega
theorem thm7_strictly_beats_song_157_59 : 463 * 59 < 157 * 174 := by omega

/-! ## Theorem 8 (Link-free pure-source `u_all = 0, m = p`, `η = 0`): `200 * tau + c_Delta <= 528 * nu` (`66/25`) -/

theorem thm8_linkfree_puresource_eta0_66_25
    (s : BaselineState) (jk : JointKonigHyp s) (d2 : LemmaD2Hyp s)
    (d3 : JointKonigD3ColHyp s jk d2)
    (huall0 : s.u_all = 0)
    (hp0 : s.p0 = 0) (hp1 : s.p1 = 0) (hp2 : s.p2 = 0)
    (h52b : s.fs + s.fh ≤ s.u_all + s.fpair) :
    200 * s.tau + s.c_delta_unit ≤ 528 * s.k := by
  have hc1 : 36 * (s.tau + s.p + 3 * s.eta - s.h - s.y)
      + 24 * (s.tau + s.p + 3 * s.eta - 2 * s.fs - 3 * s.fh)
      + 12 * (s.tau + s.p + 3 * s.eta - s.h - 2 * s.fs) ≤ 72 * (3 * s.k) := by
    have := s.ub_C_res; have := s.ub_C_res_star_2fs3fh; have := s.ub_C_res_star_h2fs; omega
  have hc2 : (32 * s.tau + s.c_delta_unit + 32 * s.h + 36 * s.y + 4 * s.y2 + 4 * d2.D_hinge + d3.j2
        - 48 * s.a - 48 * s.p - 16 * jk.mu - 16 * s.u - 4 * s.lam - 4 * s.b - 8 * s.j)
      + 16 * (s.tau + s.a + s.u + jk.mu) ≤ 48 * s.k + 16 * (3 * s.k) := by
    have := d3.ub_C_col_joint_D3; have := jk.ub_C_reg_joint; omega
  have hc3 : 64 * (s.tau + s.a + s.u + s.tpair)
      + 16 * (s.tau + s.lam + s.h + s.b + 3 * s.eta - s.j) ≤ 80 * (3 * s.k) := by
    have := s.ub_C_reg_tpair; have := s.ub_C_page; omega
  have hc5 : 12 * (s.b - s.lam) + 25 * (s.j - s.b)
      + 8 * (s.fpair - s.c1_pair)
      + 64 * (s.fpair - s.u - s.tpair)
      + 3 * (d3.j3p - d2.D_hinge)
      + 72 * (s.fs + s.fh - s.u_all - s.fpair) ≤ 0 := by
    have := s.ub_b_le_lam; have := s.ub_j_le_b; have := s.ub_fpair_le_c1_pair
    have := s.ub_tpair_ge_fpair_minus_u; have := d3.ub_j3p_le_D
    omega
  have heq : -24 * (s.a + s.m + s.eta - s.k)
      + 8 * (s.c1_pair + s.u_all - s.a)
      - 24 * (s.p + s.p0 + s.p1 + s.p2 - s.m)
      + (d3.j1 + d3.j2 + d3.j3p - s.j)
      - (d3.j1 + 2 * d3.j2 + 2 * d3.j3p + d2.D_hinge - s.b)
      + 64 * s.u_all + 24 * s.p0 + 24 * s.p1 + 24 * s.p2 = 0 := by
    have := s.eq_k_partition; have := s.eq_paired_root_touch_split
    have := s.eq_residual_partition; have := d3.eq_j_split; have := d3.eq_b_split
    omega
  have _ := s.hc_delta_unit; have _ := s.heta; have _ := s.hy2; have _ := d3.hj3p
  omega

theorem gap_66_25_strictly_below_8_3 : 3 * 66 = 8 * 25 - 2 := by omega

/-! ## Bonus Corollary (`u = 0` + `C_reg_b2_tpair` + D1 + D2): `229 * tau + 9 * c_Delta <= 610 * nu` -/

theorem bonus_u0_610_229
    (s : BaselineState) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (mu : Int) (hu0 : s.u = 0)
    (hcol : 8 * s.tau + s.c_delta_unit + 8 * s.h + 9 * s.y + s.y2 + d2.D_hinge
              - 12 * s.a - 12 * s.p - 4 * mu - 6 * s.u - s.lam - s.b - 2 * s.j ≤ 12 * s.k)
    (hreg_mu : s.tau + s.a + s.u + mu ≤ 3 * s.k)
    (hreg_bt : s.tau + s.a + s.u + s.b2 + s.tpair ≤ 3 * s.k) :
    229 * s.tau + 9 * s.c_delta_unit ≤ 610 * s.k := by
  have _h1 := s.ub_C_res
  have _h2 := s.ub_C_res_star_2fs3fh
  have _h3 := s.ub_C_reg_b2
  have _h4 := s.ub_C_page
  have _h5 := s.ub_C_mark
  have _h6 := s.ub_C_mark_ppp
  have _h7 := d2.ub_C_mark_ppp_U
  have _h8 := d1.ub_p2_le_b2_plus_a2
  have _h9 := d2.ub_b_pair_ge_fpair_minus_nonL
  have _h10 := d2.ub_b_pair_le_2jpair_plus_D
  have _h11 := s.ub_b_le_lam
  have _h12 := s.ub_lam_le_fs
  have _h13 := s.ub_tpair_ge_fpair_minus_u
  have _e1 := s.eq_k_partition
  have _e2 := s.eq_paired_root_touch_split
  have _e3 := s.eq_a1_a2_eq_u_all
  have _e4 := s.eq_residual_partition
  have _e5 := s.eq_wing_hit_balance
  have _e6 := s.eq_greedy_group_partition
  have _ := s.hc_delta_unit; have _ := s.heta; have _ := s.hy2; have _ := s.hy3
  have _ := s.hy4; have _ := s.hy5; have _ := s.hc3; have _ := s.hp0; have _ := d2.hD_hinge
  omega

/-! ## Song Theorem 4.2: Cluster Summation -/

def sumFst : List (Int × Int) → Int
  | [] => 0
  | (t, _) :: rest => t + sumFst rest

def sumSnd : List (Int × Int) → Int
  | [] => 0
  | (_, n) :: rest => n + sumSnd rest

theorem cluster_summation_core (A B C : Int) (clusters : List (Int × Int))
    (h : ∀ p, p ∈ clusters → A * p.1 + B ≤ C * p.2) :
    A * sumFst clusters + B * (clusters.length : Int) ≤ C * sumSnd clusters := by
  induction clusters with
  | nil => simp [sumFst, sumSnd]
  | cons hd tl ih =>
    have hhd : A * hd.1 + B ≤ C * hd.2 := h hd (by simp)
    have htl : A * sumFst tl + B * (tl.length : Int) ≤ C * sumSnd tl :=
      ih (fun p hp => h p (by simp [hp]))
    simp only [sumFst, sumSnd, List.length_cons]
    have hcast : ((tl.length + 1 : Nat) : Int) = (tl.length : Int) + 1 := by omega
    rw [hcast, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one]
    omega

theorem cluster_summation (A B C tau_G nu_G : Int) (clusters : List (Int × Int))
    (htau : tau_G ≤ sumFst clusters)
    (hnu : sumSnd clusters ≤ nu_G)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ p, p ∈ clusters → A * p.1 + B ≤ C * p.2) :
    A * tau_G + B * (clusters.length : Int) ≤ C * nu_G := by
  have hcore := cluster_summation_core A B C clusters h
  have h1 : A * tau_G ≤ A * sumFst clusters := Int.mul_le_mul_of_nonneg_left htau hA
  have h2 : C * sumSnd clusters ≤ C * nu_G := Int.mul_le_mul_of_nonneg_left hnu hC
  omega

theorem tuza_365_137_cluster_theorem (tau_G nu_G : Int) (clusters : List (Int × Int))
    (htau : tau_G ≤ sumFst clusters) (hnu : sumSnd clusters ≤ nu_G)
    (h : ∀ p, p ∈ clusters → 411 * p.1 + 4 ≤ 1095 * p.2) :
    411 * tau_G + 4 * (clusters.length : Int) ≤ 1095 * nu_G :=
  cluster_summation 411 4 1095 tau_G nu_G clusters htau hnu (by omega) (by omega) h

theorem tuza_3895_1461_cluster_theorem (tau_G nu_G : Int) (clusters : List (Int × Int))
    (htau : tau_G ≤ sumFst clusters) (hnu : sumSnd clusters ≤ nu_G)
    (h : ∀ p, p ∈ clusters → 1461 * p.1 + 15 ≤ 3895 * p.2) :
    1461 * tau_G + 15 * (clusters.length : Int) ≤ 3895 * nu_G :=
  cluster_summation 1461 15 3895 tau_G nu_G clusters htau hnu (by omega) (by omega) h

theorem tuza_269_101_cluster_theorem (tau_G nu_G : Int) (clusters : List (Int × Int))
    (htau : tau_G ≤ sumFst clusters) (hnu : sumSnd clusters ≤ nu_G)
    (h : ∀ p, p ∈ clusters → 101 * p.1 + 1 ≤ 269 * p.2) :
    101 * tau_G + 1 * (clusters.length : Int) ≤ 269 * nu_G :=
  cluster_summation 101 1 269 tau_G nu_G clusters htau hnu (by omega) (by omega) h

theorem tuza_413_155_cluster_theorem (tau_G nu_G : Int) (clusters : List (Int × Int))
    (htau : tau_G ≤ sumFst clusters) (hnu : sumSnd clusters ≤ nu_G)
    (h : ∀ p, p ∈ clusters → 155 * p.1 + 6 ≤ 413 * p.2) :
    155 * tau_G + 6 * (clusters.length : Int) ≤ 413 * nu_G :=
  cluster_summation 155 6 413 tau_G nu_G clusters htau hnu (by omega) (by omega) h

theorem tuza_485_182_cluster_theorem (tau_G nu_G : Int) (clusters : List (Int × Int))
    (htau : tau_G ≤ sumFst clusters) (hnu : sumSnd clusters ≤ nu_G)
    (h : ∀ p, p ∈ clusters → 182 * p.1 + 7 ≤ 485 * p.2) :
    182 * tau_G + 7 * (clusters.length : Int) ≤ 485 * nu_G :=
  cluster_summation 182 7 485 tau_G nu_G clusters htau hnu (by omega) (by omega) h

theorem tuza_845_317_cluster_theorem (tau_G nu_G : Int) (clusters : List (Int × Int))
    (htau : tau_G ≤ sumFst clusters) (hnu : sumSnd clusters ≤ nu_G)
    (h : ∀ p, p ∈ clusters → 317 * p.1 + 12 ≤ 845 * p.2) :
    317 * tau_G + 12 * (clusters.length : Int) ≤ 845 * nu_G :=
  cluster_summation 317 12 845 tau_G nu_G clusters htau hnu (by omega) (by omega) h

theorem tuza_3058_1147_cluster_theorem (tau_G nu_G : Int) (clusters : List (Int × Int))
    (htau : tau_G ≤ sumFst clusters) (hnu : sumSnd clusters ≤ nu_G)
    (h : ∀ p, p ∈ clusters → 1147 * p.1 + 43 ≤ 3058 * p.2) :
    1147 * tau_G + 43 * (clusters.length : Int) ≤ 3058 * nu_G :=
  cluster_summation 1147 43 3058 tau_G nu_G clusters htau hnu (by omega) (by omega) h

theorem tuza_2213_830_cluster_theorem (tau_G nu_G : Int) (clusters : List (Int × Int))
    (htau : tau_G ≤ sumFst clusters) (hnu : sumSnd clusters ≤ nu_G)
    (h : ∀ p, p ∈ clusters → 830 * p.1 + 31 ≤ 2213 * p.2) :
    830 * tau_G + 31 * (clusters.length : Int) ≤ 2213 * nu_G :=
  cluster_summation 830 31 2213 tau_G nu_G clusters htau hnu (by omega) (by omega) h

theorem tuza_197_74_cluster_theorem (tau_G nu_G : Int) (clusters : List (Int × Int))
    (htau : tau_G ≤ sumFst clusters) (hnu : sumSnd clusters ≤ nu_G)
    (h : ∀ p, p ∈ clusters → 296 * p.1 + 3 ≤ 788 * p.2) :
    296 * tau_G + 3 * (clusters.length : Int) ≤ 788 * nu_G :=
  cluster_summation 296 3 788 tau_G nu_G clusters htau hnu (by omega) (by omega) h

theorem tuza_463_174_cluster_theorem (tau_G nu_G : Int) (clusters : List (Int × Int))
    (htau : tau_G ≤ sumFst clusters) (hnu : sumSnd clusters ≤ nu_G)
    (h : ∀ p, p ∈ clusters → 696 * p.1 + 7 ≤ 1852 * p.2) :
    696 * tau_G + 7 * (clusters.length : Int) ≤ 1852 * nu_G :=
  cluster_summation 696 7 1852 tau_G nu_G clusters htau hnu (by omega) (by omega) h

theorem tuza_66_25_cluster_theorem (tau_G nu_G : Int) (clusters : List (Int × Int))
    (htau : tau_G ≤ sumFst clusters) (hnu : sumSnd clusters ≤ nu_G)
    (h : ∀ p, p ∈ clusters → 200 * p.1 + 1 ≤ 528 * p.2) :
    200 * tau_G + 1 * (clusters.length : Int) ≤ 528 * nu_G :=
  cluster_summation 200 1 528 tau_G nu_G clusters htau hnu (by omega) (by omega) h

/-! ## Primal Tightness & Ablation Witnesses -/

/-- Song Remark 5.4 `(12N, 32N)` witness: satisfies ALL baseline + Lemma D1 + Lemma D2
    constraints without Lemmas B1–C1 (`W_∂ <= 4*mu + 6*u`, `mu = 0, u = N`), attaining exact `8/3`. -/
def songRemark54State (N : Int) (hN : 0 ≤ N) : BaselineState :=
  { k := 12 * N, tau := 32 * N, a := 3 * N, m := 9 * N, p := 9 * N, eta := 0,
    c1_pair := 2 * N, c1_unp := N, c2 := 9 * N, c3 := 0,
    u := N, u_all := N, a1 := N, a2 := 0, p0 := 0, p1 := 0, p2 := 0,
    s := 6 * N, h := 3 * N, y := 2 * N, lam := N,
    y2 := 0, y3 := 0, y4 := 0, y5 := N,
    b := N, j := N, fs := N, fh := N, fpair := N, tpair := 0, b2 := 0, c_delta_unit := 0,
    hk := by omega, htau := by omega, ha := by omega, hm := by omega, hp := by omega,
    heta := by omega, hc1_pair := by omega, hc1_unp := by omega, hc2 := by omega,
    hc3 := by omega, hu := by omega, hu_all := by omega, ha1 := by omega, ha2 := by omega,
    hp0 := by omega, hp1 := by omega, hp2 := by omega, hs := by omega, hh := by omega,
    hy := by omega, hlam := by omega, hy2 := by omega, hy3 := by omega, hy4 := by omega,
    hy5 := by omega, hb := by omega, hj := by omega, hfs := by omega, hfh := by omega,
    hfpair := by omega, htpair := by omega, hb2 := by omega, hc_delta_unit := by omega,
    eq_k_partition := by omega, eq_root_occupancy_sum := by omega,
    eq_blue_edge_balance := by omega, eq_paired_root_touch_split := by omega,
    eq_a1_a2_eq_u_all := by omega, eq_residual_partition := by omega,
    eq_wing_hit_balance := by omega, eq_greedy_group_partition := by omega,
    ub_s_h_le_p := by omega, ub_b_le_lam := by omega, ub_j_le_b := by omega,
    ub_group_size_sum_le_s := by omega, ub_y_le_s := by omega, ub_u_le_p := by omega,
    ub_O_prime_flip := by omega, ub_p2_minus_u_le_3b2 := by omega,
    ub_two_b2_le_a_minus_u := by omega, ub_b2_le_p2 := by omega,
    ub_fs_le_s := by omega, ub_fh_le_h := by omega, ub_lam_le_fs := by omega,
    ub_fpair_le_c1_pair := by omega, ub_fpair_le_fs_fh := by omega,
    ub_tpair_ge_fpair_minus_u := by omega, ub_tpair_le_fpair := by omega,
    ub_tpair_le_c1_pair := by omega,
    ub_C_res := by omega, ub_C_res_star_2fs3fh := by omega, ub_C_res_star_h2fs := by omega,
    ub_C_reg_b2 := by omega, ub_C_reg_tpair := by omega, ub_C_page := by omega,
    ub_C_mark := by omega, ub_C_mark_ppp := by omega }

theorem ablation_song_remark54_witness (N : Int) (hN : 0 ≤ N) :
    let st := songRemark54State N hN
    let _d1 : LemmaD1Hyp st := ⟨by dsimp [st, songRemark54State]; omega⟩
    let d2 : LemmaD2Hyp st :=
      { j_pair := N, b_pair := N, D_hinge := 0,
        hj_pair := by omega, hb_pair := by omega, hD_hinge := by omega,
        ub_j_pair_le_j := by dsimp [st, songRemark54State]; omega,
        ub_b_pair_le_b := by dsimp [st, songRemark54State]; omega,
        ub_b_pair_le_fpair := by dsimp [st, songRemark54State]; omega,
        ub_b_pair_ge_fpair_minus_nonL := by dsimp [st, songRemark54State]; omega,
        ub_b_pair_le_2jpair_plus_D := by omega,
        ub_D_hinge_le_b_minus_j := by dsimp [st, songRemark54State]; omega,
        ub_C_mark_ppp_U := by dsimp [st, songRemark54State]; omega }
    -- Baseline coloring cover (6u penalty, mu = 0) AND C_reg_b2_tpair BOTH hold:
    (8 * st.tau + 8 * st.h + 9 * st.y + st.y2 + d2.D_hinge
      - 12 * st.a - 12 * st.p - 4 * 0 - 6 * st.u - st.lam - st.b - 2 * st.j ≤ 12 * st.k) ∧
    (st.tau + st.a + st.u + st.b2 + st.tpair ≤ 3 * st.k) ∧
    (st.tau + st.a + st.u + 0 ≤ 3 * st.k) ∧
    -- Yet ratio is EXACTLY 8/3 (proving Lemmas B1–C1 are strictly indispensable):
    3 * st.tau = 8 * st.k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp [songRemark54State]; omega)

/-- Exact scaled integer primal tightness witness (`k = 137, tau = 365`) for Theorem 1 (`365/137`),
    matching `certs/unconditional_below_8_3_cert.json` bit-for-bit. -/
def thm0PrimalWitness : BaselineState :=
  { k := 137, tau := 365, a := 42, m := 95, p := 88, eta := 0,
    c1_pair := 31, c1_unp := 4, c2 := 102, c3 := 0,
    u := 4, u_all := 11, a1 := 11, a2 := 0, p0 := 0, p1 := 7, p2 := 0,
    s := 61, h := 27, y := 15, lam := 15,
    y2 := 0, y3 := 0, y4 := 0, y5 := 0,
    b := 15, j := 11, fs := 15, fh := 4, fpair := 4, tpair := 0, b2 := 0, c_delta_unit := 0,
    hk := by omega, htau := by omega, ha := by omega, hm := by omega, hp := by omega,
    heta := by omega, hc1_pair := by omega, hc1_unp := by omega, hc2 := by omega,
    hc3 := by omega, hu := by omega, hu_all := by omega, ha1 := by omega, ha2 := by omega,
    hp0 := by omega, hp1 := by omega, hp2 := by omega, hs := by omega, hh := by omega,
    hy := by omega, hlam := by omega, hy2 := by omega, hy3 := by omega, hy4 := by omega,
    hy5 := by omega, hb := by omega, hj := by omega, hfs := by omega, hfh := by omega,
    hfpair := by omega, htpair := by omega, hb2 := by omega, hc_delta_unit := by omega,
    eq_k_partition := by omega, eq_root_occupancy_sum := by omega,
    eq_blue_edge_balance := by omega, eq_paired_root_touch_split := by omega,
    eq_a1_a2_eq_u_all := by omega, eq_residual_partition := by omega,
    eq_wing_hit_balance := by omega, eq_greedy_group_partition := by omega,
    ub_s_h_le_p := by omega, ub_b_le_lam := by omega, ub_j_le_b := by omega,
    ub_group_size_sum_le_s := by omega, ub_y_le_s := by omega, ub_u_le_p := by omega,
    ub_O_prime_flip := by omega, ub_p2_minus_u_le_3b2 := by omega,
    ub_two_b2_le_a_minus_u := by omega, ub_b2_le_p2 := by omega,
    ub_fs_le_s := by omega, ub_fh_le_h := by omega, ub_lam_le_fs := by omega,
    ub_fpair_le_c1_pair := by omega, ub_fpair_le_fs_fh := by omega,
    ub_tpair_ge_fpair_minus_u := by omega, ub_tpair_le_fpair := by omega,
    ub_tpair_le_c1_pair := by omega,
    ub_C_res := by omega, ub_C_res_star_2fs3fh := by omega, ub_C_res_star_h2fs := by omega,
    ub_C_reg_b2 := by omega, ub_C_reg_tpair := by omega, ub_C_page := by omega,
    ub_C_mark := by omega, ub_C_mark_ppp := by omega }

theorem thm0_primal_tightness_witness :
    let st := thm0PrimalWitness
    let jk : JointKonigHyp st :=
      { mu := 0, hmu := by omega,
        ub_C_col_joint := by dsimp [st, thm0PrimalWitness]; omega,
        ub_C_reg_joint := by dsimp [st, thm0PrimalWitness]; omega }
    let _d1 : LemmaD1Hyp st := ⟨by dsimp [st, thm0PrimalWitness]; omega⟩
    let d2 : LemmaD2Hyp st :=
      { j_pair := 0, b_pair := 0, D_hinge := 0,
        hj_pair := by omega, hb_pair := by omega, hD_hinge := by omega,
        ub_j_pair_le_j := by dsimp [st, thm0PrimalWitness]; omega,
        ub_b_pair_le_b := by dsimp [st, thm0PrimalWitness]; omega,
        ub_b_pair_le_fpair := by dsimp [st, thm0PrimalWitness]; omega,
        ub_b_pair_ge_fpair_minus_nonL := by dsimp [st, thm0PrimalWitness]; omega,
        ub_b_pair_le_2jpair_plus_D := by omega,
        ub_D_hinge_le_b_minus_j := by dsimp [st, thm0PrimalWitness]; omega,
        ub_C_mark_ppp_U := by dsimp [st, thm0PrimalWitness]; omega }
    let _d3 : JointKonigD3ColHyp st jk d2 :=
      { j1 := 7, j2 := 4, j3p := 0,
        hj1 := by omega, hj2 := by omega, hj3p := by omega,
        eq_j_split := by dsimp [st, thm0PrimalWitness],
        eq_b_split := by dsimp [st, d2, thm0PrimalWitness],
        ub_j3p_le_D := by dsimp [d2]; omega,
        ub_C_col_joint_D3 := by dsimp [st, jk, d2, thm0PrimalWitness]; omega }
    137 * st.tau = 365 * st.k := by
  dsimp [thm0PrimalWitness]

/-- Exact scaled integer primal tightness witness (`k = 310, tau = 826`) for Theorem 1a (`413/155`),
    matching `certs/unconditional_below_8_3_cert.json` bit-for-bit. -/
def thm1PrimalWitness : BaselineState :=
  { k := 310, tau := 826, a := 95, m := 215, p := 199, eta := 0,
    c1_pair := 70, c1_unp := 9, c2 := 231, c3 := 0,
    u := 9, u_all := 25, a1 := 16, a2 := 9, p0 := 0, p1 := 7, p2 := 9,
    s := 138, h := 61, y := 34, lam := 34,
    y2 := 0, y3 := 0, y4 := 0, y5 := 0,
    b := 34, j := 25, fs := 34, fh := 9, fpair := 9, tpair := 0, b2 := 0, c_delta_unit := 0,
    hk := by omega, htau := by omega, ha := by omega, hm := by omega, hp := by omega,
    heta := by omega, hc1_pair := by omega, hc1_unp := by omega, hc2 := by omega,
    hc3 := by omega, hu := by omega, hu_all := by omega, ha1 := by omega, ha2 := by omega,
    hp0 := by omega, hp1 := by omega, hp2 := by omega, hs := by omega, hh := by omega,
    hy := by omega, hlam := by omega, hy2 := by omega, hy3 := by omega, hy4 := by omega,
    hy5 := by omega, hb := by omega, hj := by omega, hfs := by omega, hfh := by omega,
    hfpair := by omega, htpair := by omega, hb2 := by omega, hc_delta_unit := by omega,
    eq_k_partition := by omega, eq_root_occupancy_sum := by omega,
    eq_blue_edge_balance := by omega, eq_paired_root_touch_split := by omega,
    eq_a1_a2_eq_u_all := by omega, eq_residual_partition := by omega,
    eq_wing_hit_balance := by omega, eq_greedy_group_partition := by omega,
    ub_s_h_le_p := by omega, ub_b_le_lam := by omega, ub_j_le_b := by omega,
    ub_group_size_sum_le_s := by omega, ub_y_le_s := by omega, ub_u_le_p := by omega,
    ub_O_prime_flip := by omega, ub_p2_minus_u_le_3b2 := by omega,
    ub_two_b2_le_a_minus_u := by omega, ub_b2_le_p2 := by omega,
    ub_fs_le_s := by omega, ub_fh_le_h := by omega, ub_lam_le_fs := by omega,
    ub_fpair_le_c1_pair := by omega, ub_fpair_le_fs_fh := by omega,
    ub_tpair_ge_fpair_minus_u := by omega, ub_tpair_le_fpair := by omega,
    ub_tpair_le_c1_pair := by omega,
    ub_C_res := by omega, ub_C_res_star_2fs3fh := by omega, ub_C_res_star_h2fs := by omega,
    ub_C_reg_b2 := by omega, ub_C_reg_tpair := by omega, ub_C_page := by omega,
    ub_C_mark := by omega, ub_C_mark_ppp := by omega }

theorem thm1_primal_tightness_witness :
    let st := thm1PrimalWitness
    let jk : JointKonigHyp st :=
      { mu := 0, hmu := by omega,
        ub_C_col_joint := by dsimp [st, thm1PrimalWitness]; omega,
        ub_C_reg_joint := by dsimp [st, thm1PrimalWitness]; omega }
    let _d1 : LemmaD1Hyp st := ⟨by dsimp [st, thm1PrimalWitness]; omega⟩
    let d2 : LemmaD2Hyp st :=
      { j_pair := 0, b_pair := 0, D_hinge := 0,
        hj_pair := by omega, hb_pair := by omega, hD_hinge := by omega,
        ub_j_pair_le_j := by dsimp [st, thm1PrimalWitness]; omega,
        ub_b_pair_le_b := by dsimp [st, thm1PrimalWitness]; omega,
        ub_b_pair_le_fpair := by dsimp [st, thm1PrimalWitness]; omega,
        ub_b_pair_ge_fpair_minus_nonL := by dsimp [st, thm1PrimalWitness]; omega,
        ub_b_pair_le_2jpair_plus_D := by omega,
        ub_D_hinge_le_b_minus_j := by dsimp [st, thm1PrimalWitness]; omega,
        ub_C_mark_ppp_U := by dsimp [st, thm1PrimalWitness]; omega }
    let _col : JointKonigD2ColHyp st jk d2 :=
      ⟨by dsimp [st, jk, d2, thm1PrimalWitness]; omega⟩
    155 * st.tau = 413 * st.k := by
  dsimp [thm1PrimalWitness]

private theorem int_sq2 {c1 c2 x1 x2 r1 r2 : Int}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hx1 : x1 ≤ r1) (hx2 : x2 ≤ r2)
    (hsum : c1 * x1 + c2 * x2 = c1 * r1 + c2 * r2) : x1 = r1 ∧ x2 = r2 := by
  have h1' : c1 * x1 ≤ c1 * r1 := Int.mul_le_mul_of_nonneg_left hx1 (by omega)
  have h2' : c2 * x2 ≤ c2 * r2 := Int.mul_le_mul_of_nonneg_left hx2 (by omega)
  have e1 : c1 * (r1 - x1) = 0 := by rw [Int.mul_sub]; omega
  have e2 : c2 * (r2 - x2) = 0 := by rw [Int.mul_sub]; omega
  have d1' := (Int.mul_eq_zero.mp e1).resolve_left (by omega)
  have d2' := (Int.mul_eq_zero.mp e2).resolve_left (by omega)
  exact ⟨by omega, by omega⟩

private theorem int_sq3 {c1 c2 c3 x1 x2 x3 r1 r2 r3 : Int}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3)
    (hx1 : x1 ≤ r1) (hx2 : x2 ≤ r2) (hx3 : x3 ≤ r3)
    (hsum : c1 * x1 + c2 * x2 + c3 * x3 = c1 * r1 + c2 * r2 + c3 * r3) :
    x1 = r1 ∧ x2 = r2 ∧ x3 = r3 := by
  have h1' : c1 * x1 ≤ c1 * r1 := Int.mul_le_mul_of_nonneg_left hx1 (by omega)
  have h2' : c2 * x2 ≤ c2 * r2 := Int.mul_le_mul_of_nonneg_left hx2 (by omega)
  have h3' : c3 * x3 ≤ c3 * r3 := Int.mul_le_mul_of_nonneg_left hx3 (by omega)
  have e1 : c1 * (r1 - x1) = 0 := by rw [Int.mul_sub]; omega
  have e2 : c2 * (r2 - x2) = 0 := by rw [Int.mul_sub]; omega
  have e3 : c3 * (r3 - x3) = 0 := by rw [Int.mul_sub]; omega
  have d1' := (Int.mul_eq_zero.mp e1).resolve_left (by omega)
  have d2' := (Int.mul_eq_zero.mp e2).resolve_left (by omega)
  have d3' := (Int.mul_eq_zero.mp e3).resolve_left (by omega)
  exact ⟨by omega, by omega, by omega⟩

private theorem int_sq7 {c1 c2 c3 c4 c5 c6 c7 x1 x2 x3 x4 x5 x6 x7 : Int}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hc4 : 0 < c4)
    (hc5 : 0 < c5) (hc6 : 0 < c6) (hc7 : 0 < c7)
    (hx1 : x1 ≤ 0) (hx2 : x2 ≤ 0) (hx3 : x3 ≤ 0) (hx4 : x4 ≤ 0)
    (hx5 : x5 ≤ 0) (hx6 : x6 ≤ 0) (hx7 : x7 ≤ 0)
    (hsum : c1 * x1 + c2 * x2 + c3 * x3 + c4 * x4 + c5 * x5 + c6 * x6 + c7 * x7 = 0) :
    x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 := by
  have t1 : c1 * x1 ≤ 0 := by
    have := Int.mul_le_mul_of_nonneg_left hx1 (by omega : (0 : Int) ≤ c1)
    rw [Int.mul_zero] at this; exact this
  have t2 : c2 * x2 ≤ 0 := by
    have := Int.mul_le_mul_of_nonneg_left hx2 (by omega : (0 : Int) ≤ c2)
    rw [Int.mul_zero] at this; exact this
  have t3 : c3 * x3 ≤ 0 := by
    have := Int.mul_le_mul_of_nonneg_left hx3 (by omega : (0 : Int) ≤ c3)
    rw [Int.mul_zero] at this; exact this
  have t4 : c4 * x4 ≤ 0 := by
    have := Int.mul_le_mul_of_nonneg_left hx4 (by omega : (0 : Int) ≤ c4)
    rw [Int.mul_zero] at this; exact this
  have t5 : c5 * x5 ≤ 0 := by
    have := Int.mul_le_mul_of_nonneg_left hx5 (by omega : (0 : Int) ≤ c5)
    rw [Int.mul_zero] at this; exact this
  have t6 : c6 * x6 ≤ 0 := by
    have := Int.mul_le_mul_of_nonneg_left hx6 (by omega : (0 : Int) ≤ c6)
    rw [Int.mul_zero] at this; exact this
  have t7 : c7 * x7 ≤ 0 := by
    have := Int.mul_le_mul_of_nonneg_left hx7 (by omega : (0 : Int) ≤ c7)
    rw [Int.mul_zero] at this; exact this
  exact ⟨(Int.mul_eq_zero.mp (by omega : c1 * x1 = 0)).resolve_left (by omega),
         (Int.mul_eq_zero.mp (by omega : c2 * x2 = 0)).resolve_left (by omega),
         (Int.mul_eq_zero.mp (by omega : c3 * x3 = 0)).resolve_left (by omega),
         (Int.mul_eq_zero.mp (by omega : c4 * x4 = 0)).resolve_left (by omega),
         (Int.mul_eq_zero.mp (by omega : c5 * x5 = 0)).resolve_left (by omega),
         (Int.mul_eq_zero.mp (by omega : c6 * x6 = 0)).resolve_left (by omega),
         (Int.mul_eq_zero.mp (by omega : c7 * x7 = 0)).resolve_left (by omega)⟩

private theorem optimal_face_five_buckets
    (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (d3 : JointKonigD3ColHyp s jk d2)
    (hc0 : s.c_delta_unit = 0) (hk : s.k = 137) (htau : s.tau = 365) :
    (s.eta = 0 ∧ s.y2 = 0 ∧ s.y3 = 0 ∧ s.y4 = 0 ∧ s.y5 = 0 ∧
      s.c3 = 0 ∧ s.p0 = 0 ∧ d3.j3p = 0) ∧
    (135 * (s.tau + s.p + 3 * s.eta - s.h - s.y)
      + 3 * (s.tau + s.p + 3 * s.eta - 2 * s.fs - 3 * s.fh) = 138 * (3 * s.k)) ∧
    (4 * (32 * s.tau + s.c_delta_unit + 32 * s.h + 36 * s.y + 4 * s.y2 + 4 * d2.D_hinge + d3.j2
          - 48 * s.a - 48 * s.p - 16 * jk.mu - 16 * s.u - 4 * s.lam - 4 * s.b - 8 * s.j)
        + 64 * (s.tau + s.a + s.u + jk.mu) = 4 * (48 * s.k) + 64 * (3 * s.k)) ∧
    (11 * (s.tau + s.a + s.u + s.b2)
        + 9 * (s.tau + s.a + s.u + s.tpair)
        + 7 * (s.tau + s.lam + s.h + s.b + 3 * s.eta - s.j) = 27 * (3 * s.k)) ∧
    (43 * (s.tau + 2 * s.a + s.p + s.j + s.c3 - 6 * s.eta)
        + 7 * (s.tau - 9 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair)
        + 4 * (s.tau - 9 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair + d2.j_pair)
      = 43 * (4 * s.k) + 11 * (3 * s.k)) ∧
    (11 * (s.p2 - s.b2 - s.a2)
        + 2 * (s.fpair - s.fs + s.b - s.fh - d2.b_pair)
        + 2 * (d2.b_pair - 2 * d2.j_pair - d2.D_hinge)
        + 3 * (s.b - s.lam) + 3 * (s.lam - s.fs)
        + 9 * (s.fpair - s.u - s.tpair) + 10 * (d3.j3p - d2.D_hinge) = 0) := by
  have hslack := thm0_primary_365_137_exact_slacks s jk d1 d2 d3
  have _ := s.heta; have _ := s.hy2; have _ := s.hy3; have _ := s.hy4; have _ := s.hy5
  have _ := s.hc3; have _ := s.hp0; have _ := d3.hj3p
  have heta : s.eta = 0 := by omega
  have hy2 : s.y2 = 0 := by omega
  have hy3 : s.y3 = 0 := by omega
  have hy4 : s.y4 = 0 := by omega
  have hy5 : s.y5 = 0 := by omega
  have hc3 : s.c3 = 0 := by omega
  have hp0 : s.p0 = 0 := by omega
  have hj3p : d3.j3p = 0 := by omega
  have hc1_le : 135 * (s.tau + s.p + 3 * s.eta - s.h - s.y)
      + 3 * (s.tau + s.p + 3 * s.eta - 2 * s.fs - 3 * s.fh) ≤ 138 * (3 * s.k) := by
    have := s.ub_C_res; have := s.ub_C_res_star_2fs3fh; omega
  have hc2_le : 4 * (32 * s.tau + s.c_delta_unit + 32 * s.h + 36 * s.y + 4 * s.y2 + 4 * d2.D_hinge + d3.j2
        - 48 * s.a - 48 * s.p - 16 * jk.mu - 16 * s.u - 4 * s.lam - 4 * s.b - 8 * s.j)
      + 64 * (s.tau + s.a + s.u + jk.mu) ≤ 4 * (48 * s.k) + 64 * (3 * s.k) := by
    have := d3.ub_C_col_joint_D3; have := jk.ub_C_reg_joint; omega
  have hc3_le : 11 * (s.tau + s.a + s.u + s.b2)
      + 9 * (s.tau + s.a + s.u + s.tpair)
      + 7 * (s.tau + s.lam + s.h + s.b + 3 * s.eta - s.j) ≤ 27 * (3 * s.k) := by
    have := s.ub_C_reg_b2; have := s.ub_C_reg_tpair; have := s.ub_C_page; omega
  have hc4_le : 43 * (s.tau + 2 * s.a + s.p + s.j + s.c3 - 6 * s.eta)
      + 7 * (s.tau - 9 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair)
      + 4 * (s.tau - 9 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair + d2.j_pair)
      ≤ 43 * (4 * s.k) + 11 * (3 * s.k) := by
    have := s.ub_C_mark; have := s.ub_C_mark_ppp; have := d2.ub_C_mark_ppp_U; omega
  have hc5_le : 11 * (s.p2 - s.b2 - s.a2)
      + 2 * (s.fpair - s.fs + s.b - s.fh - d2.b_pair)
      + 2 * (d2.b_pair - 2 * d2.j_pair - d2.D_hinge)
      + 3 * (s.b - s.lam) + 3 * (s.lam - s.fs)
      + 9 * (s.fpair - s.u - s.tpair) + 10 * (d3.j3p - d2.D_hinge) ≤ 0 := by
    have := d1.ub_p2_le_b2_plus_a2
    have := d2.ub_b_pair_ge_fpair_minus_nonL
    have := d2.ub_b_pair_le_2jpair_plus_D
    have := s.ub_b_le_lam; have := s.ub_lam_le_fs
    have := s.ub_tpair_ge_fpair_minus_u; have := d3.ub_j3p_le_D
    omega
  have heq : 11 * (s.a + s.m + s.eta - s.k)
      - 11 * (s.c1_pair + s.u_all - s.a)
      - 11 * (s.a1 + s.a2 - s.u_all)
      + 11 * (s.p + s.p0 + s.p1 + s.p2 - s.m)
      + 11 * (s.a1 + 2 * s.a2 - s.u - s.p1 - 2 * s.p2)
      + 9 * (s.lam + s.y2 + s.y3 + s.y4 + s.y5 - s.y)
      + 4 * (d3.j1 + d3.j2 + d3.j3p - s.j)
      - 4 * (d3.j1 + 2 * d3.j2 + 2 * d3.j3p + d2.D_hinge - s.b) = 0 := by
    have := s.eq_k_partition; have := s.eq_paired_root_touch_split
    have := s.eq_a1_a2_eq_u_all; have := s.eq_residual_partition
    have := s.eq_wing_hit_balance; have := s.eq_greedy_group_partition
    have := d3.eq_j_split; have := d3.eq_b_split
    omega
  have hsum_id :
      (135 * (s.tau + s.p + 3 * s.eta - s.h - s.y)
        + 3 * (s.tau + s.p + 3 * s.eta - 2 * s.fs - 3 * s.fh))
      + (4 * (32 * s.tau + s.c_delta_unit + 32 * s.h + 36 * s.y + 4 * s.y2 + 4 * d2.D_hinge + d3.j2
            - 48 * s.a - 48 * s.p - 16 * jk.mu - 16 * s.u - 4 * s.lam - 4 * s.b - 8 * s.j)
          + 64 * (s.tau + s.a + s.u + jk.mu))
      + (11 * (s.tau + s.a + s.u + s.b2)
          + 9 * (s.tau + s.a + s.u + s.tpair)
          + 7 * (s.tau + s.lam + s.h + s.b + 3 * s.eta - s.j))
      + (43 * (s.tau + 2 * s.a + s.p + s.j + s.c3 - 6 * s.eta)
          + 7 * (s.tau - 9 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair)
          + 4 * (s.tau - 9 * s.eta + s.c1_pair + s.fs + s.fh - s.fpair + d2.j_pair))
      + (11 * (s.p2 - s.b2 - s.a2)
          + 2 * (s.fpair - s.fs + s.b - s.fh - d2.b_pair)
          + 2 * (d2.b_pair - 2 * d2.j_pair - d2.D_hinge)
          + 3 * (s.b - s.lam) + 3 * (s.lam - s.fs)
          + 9 * (s.fpair - s.u - s.tpair) + 10 * (d3.j3p - d2.D_hinge))
      + (11 * (s.a + s.m + s.eta - s.k)
          - 11 * (s.c1_pair + s.u_all - s.a)
          - 11 * (s.a1 + s.a2 - s.u_all)
          + 11 * (s.p + s.p0 + s.p1 + s.p2 - s.m)
          + 11 * (s.a1 + 2 * s.a2 - s.u - s.p1 - 2 * s.p2)
          + 9 * (s.lam + s.y2 + s.y3 + s.y4 + s.y5 - s.y)
          + 4 * (d3.j1 + d3.j2 + d3.j3p - s.j)
          - 4 * (d3.j1 + 2 * d3.j2 + 2 * d3.j3p + d2.D_hinge - s.b))
      = 411 * s.tau + 4 * s.c_delta_unit + 89 * s.eta + 25 * s.y2 + 9 * s.y3
          + 9 * s.y4 + 9 * s.y5 + 43 * s.c3 + 11 * s.p0 + 6 * d3.j3p - 11 * s.k := by
    omega
  have hrhs_eq :
      138 * (3 * s.k) + (4 * (48 * s.k) + 64 * (3 * s.k)) + 27 * (3 * s.k)
      + (43 * (4 * s.k) + 11 * (3 * s.k)) + 0
      = 411 * s.tau + 4 * s.c_delta_unit + 89 * s.eta + 25 * s.y2 + 9 * s.y3
        + 9 * s.y4 + 9 * s.y5 + 43 * s.c3 + 11 * s.p0 + 6 * d3.j3p - 11 * s.k := by
    omega
  exact ⟨⟨heta, hy2, hy3, hy4, hy5, hc3, hp0, hj3p⟩,
         by omega, by omega, by omega, by omega, by omega⟩

private theorem optimal_face_unpack_bucket5
    (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (d3 : JointKonigD3ColHyp s jk d2)
    (hc5_eq :
      11 * (s.p2 - s.b2 - s.a2)
        + 2 * (s.fpair - s.fs + s.b - s.fh - d2.b_pair)
        + 2 * (d2.b_pair - 2 * d2.j_pair - d2.D_hinge)
        + 3 * (s.b - s.lam) + 3 * (s.lam - s.fs)
        + 9 * (s.fpair - s.u - s.tpair) + 10 * (d3.j3p - d2.D_hinge) = 0) :
    s.fpair - s.fs + s.b - s.fh - d2.b_pair = 0 ∧
    d2.b_pair - 2 * d2.j_pair - d2.D_hinge = 0 ∧
    s.b - s.lam = 0 ∧
    s.lam - s.fs = 0 ∧
    s.fpair - s.u - s.tpair = 0 ∧
    d3.j3p - d2.D_hinge = 0 := by
  have hx1 : s.p2 - s.b2 - s.a2 ≤ 0 := by have := d1.ub_p2_le_b2_plus_a2; omega
  have hx2 : s.fpair - s.fs + s.b - s.fh - d2.b_pair ≤ 0 := by
    have := d2.ub_b_pair_ge_fpair_minus_nonL; omega
  have hx3 : d2.b_pair - 2 * d2.j_pair - d2.D_hinge ≤ 0 := by
    have := d2.ub_b_pair_le_2jpair_plus_D; omega
  have hx4 : s.b - s.lam ≤ 0 := by have := s.ub_b_le_lam; omega
  have hx5 : s.lam - s.fs ≤ 0 := by have := s.ub_lam_le_fs; omega
  have hx6 : s.fpair - s.u - s.tpair ≤ 0 := by have := s.ub_tpair_ge_fpair_minus_u; omega
  have hx7 : d3.j3p - d2.D_hinge ≤ 0 := by have := d3.ub_j3p_le_D; omega
  obtain ⟨_, e2, e3, e4, e5, e6, e7⟩ :=
    int_sq7 (by decide : (0 : Int) < 11) (by decide : (0 : Int) < 2) (by decide : (0 : Int) < 2)
      (by decide : (0 : Int) < 3) (by decide : (0 : Int) < 3) (by decide : (0 : Int) < 9)
      (by decide : (0 : Int) < 10)
      hx1 hx2 hx3 hx4 hx5 hx6 hx7 hc5_eq
  exact ⟨e2, e3, e4, e5, e6, e7⟩

private theorem optimal_face_linear_solve
    (a m p c1_pair c1_unp c2 u p1 p2 h y lam b j j1 j2 fs fh fpair tpair b2 mu j_pair b_pair D_hinge : Int)
    (hb2_nn : 0 ≤ b2) (_htp_nn : 0 ≤ tpair)
    (hreg_bt : 365 + a + u + b2 + tpair ≤ 3 * 137)
    (hCres_eq : 365 + p - h - y = 3 * 137)
    (hCrs_eq : 365 + p - 2 * fs - 3 * fh = 3 * 137)
    (hCcol_eq : 32 * 365 + 32 * h + 36 * y + 4 * D_hinge + j2
      - 48 * a - 48 * p - 16 * mu - 16 * u - 4 * lam - 4 * b - 8 * j = 48 * 137)
    (hCregJ_eq : 365 + a + u + mu = 3 * 137)
    (hCregb2_eq : 365 + a + u + b2 = 3 * 137)
    (hCregtp_eq : 365 + a + u + tpair = 3 * 137)
    (hCpage_eq : 365 + lam + h + b - j = 3 * 137)
    (hCmark_eq : 365 + 2 * a + p + j = 4 * 137)
    (hCmkp_eq : 365 + c1_pair + fs + fh - fpair = 3 * 137)
    (hCmkpU_eq : 365 + c1_pair + fs + fh - fpair + j_pair = 3 * 137)
    (e2 : fpair - fs + b - fh - b_pair = 0)
    (e3 : b_pair - 2 * j_pair - D_hinge = 0)
    (e4 : b - lam = 0)
    (e5 : lam - fs = 0)
    (e6 : fpair - u - tpair = 0)
    (e7 : 0 - D_hinge = 0)
    (heq_y : lam - y = 0)
    (heq_j : j1 + j2 - j = 0)
    (heq_b : j1 + 2 * j2 + D_hinge - b = 0)
    (heq_occ : c1_pair + c1_unp + c2 = 137)
    (heq_blue : c1_pair + c1_unp + 2 * c2 + 2 * a + p = 3 * 137)
    (heq_k : a + m = 137)
    (heq_res : p + p1 + p2 - m = 0) :
    b2 = 0 ∧ tpair = 0 ∧ mu = 0 ∧ u = 4 ∧ fpair = 4 ∧ fh = 4 ∧ h = 27 ∧
    a = 42 ∧ p = 88 ∧ lam = 15 ∧ b = 15 ∧ j = 11 ∧ j1 = 7 ∧ j2 = 4 ∧
    D_hinge = 0 ∧ c1_pair = 31 ∧ c1_unp = 4 ∧ c2 = 102 ∧ p1 + p2 = 7 := by
  have htpair0 : tpair = 0 := by omega
  have hb20 : b2 = 0 := by omega
  have hmu0 : mu = 0 := by omega
  have hjp0 : j_pair = 0 := by omega
  have hD0 : D_hinge = 0 := by omega
  have hbp0 : b_pair = 0 := by omega
  have hbeq : b = lam := by omega
  have hfseq : fs = lam := by omega
  have hfp_u : fpair = u := by omega
  have hfh_u : fh = u := by omega
  have hyeq : y = lam := by omega
  have h_a_u : a + u = 46 := by omega
  have h_p_h : p - h - lam = 46 := by omega
  have h_p_u : p - 2 * lam - 3 * u = 46 := by omega
  have h_h_u : h = lam + 3 * u := by omega
  have h_j_u : j = 3 * lam + 3 * u - 46 := by omega
  have h_j2_u : j2 = 46 - 2 * lam - 3 * u := by omega
  have h_2a_pj : 2 * a + p + j = 183 := by omega
  have h_lin1 : 5 * lam + 4 * u = 91 := by omega
  have h_32col : 32 * 365 + 32 * h + 28 * lam + j2 - 48 * a - 48 * p - 16 * u - 8 * j = 48 * 137 := by omega
  have h_lin2 : 62 * lam + 43 * u = 1102 := by omega
  have hu4 : u = 4 := by omega
  have hlam15 : lam = 15 := by omega
  have hfp4 : fpair = 4 := by rw [hfp_u, hu4]
  have hfh4 : fh = 4 := by rw [hfh_u, hu4]
  have hh27 : h = 27 := by rw [h_h_u, hlam15, hu4]; decide
  have ha42 : a = 42 := by rw [hu4] at h_a_u; omega
  have hp88 : p = 88 := by rw [hlam15, hu4] at h_p_u; omega
  have hb15 : b = 15 := by rw [hbeq, hlam15]
  have hj11 : j = 11 := by rw [h_j_u, hlam15, hu4]; decide
  have hj24 : j2 = 4 := by rw [h_j2_u, hlam15, hu4]; decide
  have hj17 : j1 = 7 := by rw [hj11, hj24] at heq_j; omega
  have hc1p31 : c1_pair = 31 := by rw [hfseq, hlam15, hfh4, hfp4] at hCmkp_eq; omega
  have hc2_102 : c2 = 102 := by rw [ha42, hp88] at heq_blue; omega
  have hc1u4 : c1_unp = 4 := by rw [hc1p31, hc2_102] at heq_occ; omega
  have hp12 : p1 + p2 = 7 := by rw [ha42] at heq_k; rw [hp88] at heq_res; omega
  exact ⟨hb20, htpair0, hmu0, hu4, hfp4, hfh4, hh27, ha42, hp88,
         hlam15, hb15, hj11, hj17, hj24, hD0, hc1p31, hc1u4, hc2_102, hp12⟩

/-- **Complementary-Slackness Collapse of the `365/137` Optimal Face**:
    Whenever a homogeneous LP state (`c_delta_unit = 0`) attains `k = 137, tau = 365`
    and satisfies Song Theorem 5.1 (`tau + a + u + b2 + tpair ≤ 3 * k`), every slack
    and every positive-multiplier Farkas row is pinned to exact equality, rigidly
    forcing `u = fpair = fh = 4`, `b2 = tpair = mu = eta = 0`, `h = 27`, `a = 42`,
    `p = 88`, `lam = b = 15`, `j = 11` (`j1 = 7, j2 = 4`), `c1_pair = 31`, `c1_unp = 4`,
    `c2 = 102`, `c3 = 0`, `p0 = 0`, and `p1 + p2 = 7`. -/
theorem thm_optimal_face_365_137_collapse
    (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (d3 : JointKonigD3ColHyp s jk d2)
    (hreg_bt : s.tau + s.a + s.u + s.b2 + s.tpair ≤ 3 * s.k)
    (hc0 : s.c_delta_unit = 0)
    (hk : s.k = 137) (htau : s.tau = 365) :
    s.eta = 0 ∧ s.b2 = 0 ∧ s.tpair = 0 ∧ jk.mu = 0 ∧
    s.u = 4 ∧ s.fpair = 4 ∧ s.fh = 4 ∧ s.h = 27 ∧
    s.a = 42 ∧ s.p = 88 ∧ s.lam = 15 ∧ s.b = 15 ∧
    s.j = 11 ∧ d3.j1 = 7 ∧ d3.j2 = 4 ∧ d3.j3p = 0 ∧
    d2.D_hinge = 0 ∧ s.c1_pair = 31 ∧ s.c1_unp = 4 ∧
    s.c2 = 102 ∧ s.c3 = 0 ∧ s.p0 = 0 ∧ s.p1 + s.p2 = 7 := by
  obtain ⟨⟨heta, hy2, hy3, hy4, hy5, hc3, hp0, hj3p⟩,
          hc1_eq, hc2_eq, hc3_eq, hc4_eq, hc5_eq⟩ :=
    optimal_face_five_buckets s jk d1 d2 d3 hc0 hk htau
  obtain ⟨hCres_eq, hCrs_eq⟩ :=
    int_sq2 (by decide : (0 : Int) < 135) (by decide : (0 : Int) < 3)
      s.ub_C_res s.ub_C_res_star_2fs3fh (by rw [hc1_eq]; omega)
  obtain ⟨hCcol_eq, hCregJ_eq⟩ :=
    int_sq2 (by decide : (0 : Int) < 4) (by decide : (0 : Int) < 64)
      d3.ub_C_col_joint_D3 jk.ub_C_reg_joint hc2_eq
  obtain ⟨hCregb2_eq, hCregtp_eq, hCpage_eq⟩ :=
    int_sq3 (by decide : (0 : Int) < 11) (by decide : (0 : Int) < 9) (by decide : (0 : Int) < 7)
      s.ub_C_reg_b2 s.ub_C_reg_tpair s.ub_C_page (by rw [hc3_eq]; omega)
  obtain ⟨hCmark_eq, hCmkp_eq, hCmkpU_eq⟩ :=
    int_sq3 (by decide : (0 : Int) < 43) (by decide : (0 : Int) < 7) (by decide : (0 : Int) < 4)
      s.ub_C_mark s.ub_C_mark_ppp d2.ub_C_mark_ppp_U (by rw [hc4_eq]; omega)
  obtain ⟨e2, e3, e4, e5, e6, e7⟩ := optimal_face_unpack_bucket5 s jk d1 d2 d3 hc5_eq
  clear hc1_eq hc2_eq hc3_eq hc4_eq hc5_eq
  have heq_y : s.lam - s.y = 0 := by
    have h := s.eq_greedy_group_partition
    rw [hy2, hy3, hy4, hy5] at h
    simp only [Int.add_zero] at h; exact h
  have heq_j : d3.j1 + d3.j2 - s.j = 0 := by
    have h := d3.eq_j_split; rw [hj3p, Int.add_zero] at h; exact h
  have heq_b : d3.j1 + 2 * d3.j2 + d2.D_hinge - s.b = 0 := by
    have h := d3.eq_b_split; rw [hj3p] at h
    simp only [Int.mul_zero, Int.add_zero] at h; exact h
  have heq_occ : s.c1_pair + s.c1_unp + s.c2 = 137 := by
    have h := s.eq_root_occupancy_sum; rw [hc3, hk, Int.add_zero] at h; exact h
  have heq_blue : s.c1_pair + s.c1_unp + 2 * s.c2 + 2 * s.a + s.p = 3 * 137 := by
    have h := s.eq_blue_edge_balance; rw [hc3, heta, hk] at h
    simp only [Int.mul_zero, Int.add_zero] at h; exact h
  have heq_k : s.a + s.m = 137 := by
    have h := s.eq_k_partition; rw [heta, hk, Int.add_zero] at h; exact h
  have heq_res : s.p + s.p1 + s.p2 - s.m = 0 := by
    have h := s.eq_residual_partition; rw [hp0, Int.add_zero] at h; exact h
  rw [hk, htau] at hreg_bt hCregJ_eq hCregb2_eq hCregtp_eq
  rw [hk, htau, heta] at hCres_eq hCrs_eq hCpage_eq hCmkp_eq hCmkpU_eq
  rw [hk, htau, heta, hc3] at hCmark_eq
  rw [hk, htau, hc0, hy2] at hCcol_eq
  rw [hj3p] at e7
  simp only [Int.mul_zero, Int.add_zero, Int.sub_zero] at hCres_eq hCrs_eq hCpage_eq hCmark_eq hCmkp_eq hCmkpU_eq hCcol_eq
  obtain ⟨hb20, htp0, hmu0, hu4, hfp4, hfh4, hh27, ha42, hp88, hlam15, hb15, hj11, hj17, hj24,
          hD0, hc1p31, hc1u4, hc2_102, hp12⟩ :=
    optimal_face_linear_solve s.a s.m s.p s.c1_pair s.c1_unp s.c2 s.u s.p1 s.p2 s.h s.y s.lam s.b
      s.j d3.j1 d3.j2 s.fs s.fh s.fpair s.tpair s.b2 jk.mu d2.j_pair d2.b_pair d2.D_hinge
      s.hb2 s.htpair hreg_bt
      hCres_eq hCrs_eq hCcol_eq hCregJ_eq hCregb2_eq hCregtp_eq hCpage_eq hCmark_eq
      hCmkp_eq hCmkpU_eq e2 e3 e4 e5 e6 e7 heq_y heq_j heq_b heq_occ heq_blue heq_k heq_res
  exact ⟨heta, hb20, htp0, hmu0, hu4, hfp4, hfh4, hh27, ha42, hp88, hlam15, hb15,
         hj11, hj17, hj24, hj3p, hD0, hc1p31, hc1u4, hc2_102, hc3, hp0, hp12⟩

end Tuza413
