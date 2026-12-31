/-!
# Layer 1: Exact Integer Farkas Certificates, Cluster Summation, Ablations & Primal Witnesses

Pure Lean 4 (zero Mathlib, zero `sorry`, zero global `axiom`, zero `native_decide`).
Every hypothesis from Vuong (`arXiv:2612.12882`) and Song (`hexagon:2612.00916v1`)
is passed explicitly as a `structure` field.

Certified unconditional ladder:
- Theorem 1  (PRIMARY, Joint-König + D1 + D2): `155 * tau + 6 * c_Delta <= 413 * nu`
- Theorem 1b (Joint-König + D1):              `182 * tau + 7 * c_Delta <= 485 * nu`
- Theorem 2  (Joint-König only, Lemma C1):    `317 * tau + 12 * c_Delta <= 845 * nu`
- Theorem 3  (Separate Model B):              `1147 * tau + 43 * c_Delta <= 3058 * nu`
- Theorem 4  (Separate Pure-König):           `830 * tau + 31 * c_Delta <= 2213 * nu`
- Bonus (u = 0, C_reg_b2_tpair + D1 + D2):    `229 * tau + 9 * c_Delta <= 610 * nu`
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

/-- Joint-König hypothesis (Theorem C1): `H_all = (L_∂, R_∂)` with matching `M_all` of size `mu`. -/
structure JointKonigHyp (s : BaselineState) where
  mu : Int
  hmu : 0 ≤ mu
  ub_C_col_joint :
    8 * s.tau + 8 * s.c_delta_unit + 8 * s.h + 9 * s.y + s.y2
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

/-- Joint-König coloring cover sharpened with Lemma D2(1)'s `D_hinge` slack. -/
structure JointKonigD2ColHyp (s : BaselineState) (jk : JointKonigHyp s) (d2 : LemmaD2Hyp s) where
  ub_C_col_joint_Dhinge :
    8 * s.tau + 8 * s.c_delta_unit + 8 * s.h + 9 * s.y + s.y2 + d2.D_hinge
      - 12 * s.a - 12 * s.p - 4 * jk.mu - 4 * s.u - s.lam - s.b - 2 * s.j ≤ 12 * s.k

/-! ## Theorem 1 (PRIMARY): `155 * tau + 6 * c_Delta <= 413 * nu` (`413/155`) -/

theorem thm1_main_exact_slacks
    (s : BaselineState) (jk : JointKonigHyp s) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (col : JointKonigD2ColHyp s jk d2) :
    155 * s.tau + 48 * s.c_delta_unit + 35 * s.eta + 9 * s.y2 + 3 * s.y3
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
    182 * s.tau + 56 * s.c_delta_unit + 47 * s.eta + 10 * s.y2 + 3 * s.y3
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
    317 * s.tau + 96 * s.c_delta_unit + 107 * s.eta + 5 * s.u + 15 * s.y2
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
    8 * s.tau + 8 * s.c_delta_unit + 8 * s.h + 9 * s.y + s.y2
      - 12 * s.a - 12 * s.p - 4 * mu - 4 * s.u - s.lam - s.b - 2 * s.j
      - 2 * m1 - 3 * m2 - 4 * m3 ≤ 12 * s.k
  ub_C_reg_mu : s.tau + s.a + s.u + mu ≤ 3 * s.k
  ub_C_reg_muB : s.tau + s.a + s.u + mu_B ≤ 3 * s.k

theorem thm3_exact_slacks (s : BaselineState) (mb : SeparateModelBHyp s) :
    1147 * s.tau + 344 * s.c_delta_unit + 442 * s.eta + 49 * s.y2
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
    8 * s.tau + 8 * s.c_delta_unit + 8 * s.h + 9 * s.y + s.y2
      - 12 * s.a - 12 * s.p - 4 * mu - 6 * s.u - s.lam - s.b - 2 * s.j ≤ 12 * s.k
  ub_C_col_konig :
    8 * s.tau + 8 * s.c_delta_unit + 8 * s.h + 9 * s.y + s.y2
      - 12 * s.a - 12 * s.p - 4 * mu - 4 * s.u - s.lam - s.b - 2 * s.j - 4 * mu_B ≤ 12 * s.k
  ub_C_reg_mu : s.tau + s.a + s.u + mu ≤ 3 * s.k
  ub_C_reg_muB : s.tau + s.a + s.u + mu_B ≤ 3 * s.k

theorem thm4_exact_slacks (s : BaselineState) (pk : SeparatePureKonigHyp s) :
    1660 * s.tau + 496 * s.c_delta_unit + 670 * s.eta + 68 * s.y2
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

/-! ## Bonus Corollary (`u = 0` + `C_reg_b2_tpair` + D1 + D2): `229 * tau + 9 * c_Delta <= 610 * nu` -/

theorem bonus_u0_610_229
    (s : BaselineState) (d1 : LemmaD1Hyp s) (d2 : LemmaD2Hyp s)
    (mu : Int) (hu0 : s.u = 0)
    (hcol : 8 * s.tau + 8 * s.c_delta_unit + 8 * s.h + 9 * s.y + s.y2 + d2.D_hinge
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

/-- Exact scaled integer primal tightness witness (`k = 310, tau = 826`) for Theorem 1 (`413/155`),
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

end Tuza413
