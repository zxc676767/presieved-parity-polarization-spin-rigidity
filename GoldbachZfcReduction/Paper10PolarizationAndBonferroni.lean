import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

/-
Module 1 (`Paper10PolarizationAndBonferroni.lean`):
Standalone pure-ZFC formalization of Theorems 1.1 and 1.2 of Paper 10:
- Theorem 1.1: Level-1/2 pre-sieved `(2 * d_X)`-coprime Selberg B-spline parity-polarization
  balance (`M_+ + M_- = M_2`), single-spin negative dominance `M_- > (4 / 5) * M_2` and
  `609 / 704 > 865 / 1000` pre-sieved benchmark, reflected-support pair collision `M_{--} > (3 / 5) * M_2`
  and single-shift negative hit `> (3 / 5) * M_2`, single-leg asymmetric parity-flip Boolean
  identity, four-quadrant `max(P_{--}, P_{-+}) > (2 / 5) * M_2` dichotomy and simultaneous
  `> (3 / 10) * M_2` Chowla double-channel squeeze, and inductive `L`-step Boolean shift-chain
  persistent-negative or adjacent-flip dichotomy.
- Theorem 1.2: Mesoscopic shift exponent saddle `kappa* = 3 / 4` uniquely maximizing
  `min(1 - kappa, kappa - 1 / 2) = 1 / 4` (minimizing `max(kappa - 1, 1 / 2 - kappa) = -1 / 4`),
  divisor-aligned shift `h = 2 * d_X * r` coprimality invariance along both Goldbach legs,
  common-factor pollution exclusion, `(2 * d_X)`-unit LCM shift uniqueness and mod-3 `+2 / 3`
  contamination elimination, weighted positive-support second-moment convexity
  `(∑ w_i * n_i)^2 ≤ (∑_{n_i > 0} w_i) * (∑ w_i * n_i^2)`, `K = 4` breakthrough across the `1 / 3`
  Bonferroni barrier at density `3 / 10 < 1 / 3` plus mesoscopic `K ≥ 100` `> 2 / 25 = 8%`
  triple-negative overlap, and reverse-Markov mesoscopic star-cluster forcing (`> 1 / 8 = 12.5%`
  carrying `≥ 1 / 5` negative star density and parameter-free `> 1 / 5 = 20%` quarter-star dichotomy).
-/

namespace GoldbachZfcReduction

-- ============================================================================
-- Theorem 1.1: Pre-Sieved Selberg B-Spline Parity-Polarization Balance
-- ============================================================================

/--
Theorem 1.1(a): Weighted unit-spin parity partition balance `M_+ + M_- = M_2`, signed correlation
decomposition `M_+ - M_- = C_0`, and non-negativity of both parity channels.
-/
theorem paper10_thm1_1_spin_partition_balance_and_correlation_identities
    {ι : Type*} (S : Finset ι) (w s : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hs : ∀ i ∈ S, (s i) ^ 2 = 1) :
    let M2 := ∑ i ∈ S, w i
    let C0 := ∑ i ∈ S, w i * s i
    let M_pos := ∑ i ∈ S, w i * ((1 + s i) / 2)
    let M_neg := ∑ i ∈ S, w i * ((1 - s i) / 2)
    (M_pos + M_neg = M2) ∧
    (M_pos - M_neg = C0) ∧
    (M_neg = (M2 - C0) / 2 ∧ 0 ≤ M_pos ∧ 0 ≤ M_neg) := by
  dsimp only
  have hsum :
      (∑ i ∈ S, w i * ((1 + s i) / 2)) + (∑ i ∈ S, w i * ((1 - s i) / 2)) =
        ∑ i ∈ S, w i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hdiff :
      (∑ i ∈ S, w i * ((1 + s i) / 2)) - (∑ i ∈ S, w i * ((1 - s i) / 2)) =
        ∑ i ∈ S, w i * s i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hpos_nn : 0 ≤ ∑ i ∈ S, w i * ((1 + s i) / 2) := by
    refine Finset.sum_nonneg ?_
    intro i hi
    have hsq : 0 ≤ (1 + s i) ^ 2 := sq_nonneg (1 + s i)
    have hexp : (1 + s i) ^ 2 = 2 * (1 + s i) := by
      calc (1 + s i) ^ 2 = 1 + 2 * s i + (s i) ^ 2 := by ring
        _ = 1 + 2 * s i + 1 := by rw [hs i hi]
        _ = 2 * (1 + s i) := by ring
    exact mul_nonneg (hw i hi) (by linarith)
  have hneg_nn : 0 ≤ ∑ i ∈ S, w i * ((1 - s i) / 2) := by
    refine Finset.sum_nonneg ?_
    intro i hi
    have hsq : 0 ≤ (1 - s i) ^ 2 := sq_nonneg (1 - s i)
    have hexp : (1 - s i) ^ 2 = 2 * (1 - s i) := by
      calc (1 - s i) ^ 2 = 1 - 2 * s i + (s i) ^ 2 := by ring
        _ = 1 - 2 * s i + 1 := by rw [hs i hi]
        _ = 2 * (1 - s i) := by ring
    exact mul_nonneg (hw i hi) (by linarith)
  exact ⟨hsum, hdiff, ⟨by linarith, hpos_nn, hneg_nn⟩⟩

/--
Theorem 1.1(b): Level-1/2 Selberg B-spline single-spin negative parity dominance `M_- > (4 / 5) * M_2`
(`M_+ < (1 / 5) * M_2`) under `tau_sel ≤ -601134 / 10^6`, together with the pre-sieved `(2 * d_X)`-coprime
benchmark `609 / 704 > 865 / 1000 > 4 / 5`.
-/
theorem paper10_thm1_1_single_spin_negative_dominance_and_presieved_benchmark
    (M2 M_pos M_neg tau_sel : ℝ)
    (hM2 : 0 < M2)
    (hbal : M_pos + M_neg = M2)
    (hcor : M_pos - M_neg = tau_sel * M2)
    (hsel : tau_sel ≤ -601134 / 1000000) :
    ((4 / 5) * M2 < M_neg) ∧
    (M_pos < (1 / 5) * M2) ∧
    ((865 : ℝ) / 1000 < 609 / 704 ∧ (4 : ℝ) / 5 < 609 / 704) := by
  have htm : tau_sel * M2 ≤ (-601134 / 1000000) * M2 :=
    mul_le_mul_of_nonneg_right hsel (le_of_lt hM2)
  refine ⟨by linarith, by linarith, ⟨by norm_num, by norm_num⟩⟩

/--
Theorem 1.1(c): Reflected-support double-negative pair collision `M_{--} > (3 / 5) * M_2` and
single-shift negative hit `W_minus / 2 > (13 / 20) * M_2 > (3 / 5) * M_2` (plus zero-CS dichotomy
across all even `X`).
-/
theorem paper10_thm1_1_reflected_support_pair_collision_and_single_shift_hit
    (M2 M_mm M_mp M_pm M_pp W_minus tau_sel tau_shift_d tau_unw_cop eps_d : ℝ)
    (hM2 : 0 < M2)
    (hpp : 0 ≤ M_pp)
    (htot : M_mm + M_mp + M_pm + M_pp = M2)
    (hneg1 : (4 / 5) * M2 < M_mm + M_mp)
    (hneg2 : (4 / 5) * M2 < M_mm + M_pm)
    (hsel : tau_sel ≤ -601134 / 1000000)
    (_hd_lo : -eps_d ≤ tau_shift_d - tau_unw_cop)
    (hd_hi : tau_shift_d - tau_unw_cop ≤ eps_d)
    (heps : eps_d ≤ 567 / 1000000)
    (hW : W_minus = (1 - (tau_sel + tau_shift_d) / 2) * M2) :
    ((3 / 5) * M2 < M_mm) ∧
    (tau_unw_cop ≤ 0 → (13 / 20) * M2 < W_minus / 2 ∧ (3 / 5) * M2 < W_minus / 2) ∧
    ((13 / 20) * M2 < W_minus / 2 ∨ (0 < tau_unw_cop ∧ (3 / 5) < tau_unw_cop - tau_sel)) := by
  have hmm : (3 / 5) * M2 < M_mm := by linarith
  have hcond : tau_unw_cop ≤ 0 → (13 / 20) * M2 < W_minus / 2 ∧ (3 / 5) * M2 < W_minus / 2 := by
    intro htau
    have hcoeff : (13 / 10 : ℝ) < 1 - (tau_sel + tau_shift_d) / 2 := by linarith
    have hmul : (13 / 10) * M2 < (1 - (tau_sel + tau_shift_d) / 2) * M2 :=
      mul_lt_mul_of_pos_right hcoeff hM2
    have h13 : (13 / 20) * M2 < W_minus / 2 := by linarith
    exact ⟨h13, by linarith⟩
  refine ⟨hmm, hcond, ?_⟩
  rcases le_or_lt tau_unw_cop 0 with hle | hgt
  · exact Or.inl (hcond hle).1
  · exact Or.inr ⟨hgt, by linarith⟩

/--
Theorem 1.1(d): Single-leg asymmetric parity-flip Boolean identity over `ℤ`: a Goldbach pair
transition from negative spin (`lm * lxm = -1`) to positive spin (`lmh * lxmh = 1`) flips parity
on exactly one leg (`(lm * lmh) * (lxm * lxmh) = -1` and `lm * lmh + lxm * lxmh = 0`).
-/
theorem paper10_thm1_1_single_leg_asymmetric_flip_boolean_identity
    (lm lxm lmh lxmh : ℤ)
    (hlm : lm = -1 ∨ lm = 1) (hlxm : lxm = -1 ∨ lxm = 1)
    (hlmh : lmh = -1 ∨ lmh = 1) (hlxmh : lxmh = -1 ∨ lxmh = 1)
    (hbase : lm * lxm = -1) (hshift : lmh * lxmh = 1) :
    ((lm * lmh) * (lxm * lxmh) = -1) ∧ (lm * lmh + lxm * lxmh = 0) := by
  rcases hlm with rfl | rfl <;>
  rcases hlxm with rfl | rfl <;>
  rcases hlmh with rfl | rfl <;>
  rcases hlxmh with rfl | rfl <;>
  omega

/--
Theorem 1.1(e): Four-quadrant base-negative conservation, parameter-free dichotomy
`max(P_{--}, P_{-+}) > (2 / 5) * M_2`, simultaneous `> (3 / 10) * M_2` double-channel forcing near
binary Chowla, and `> (4 / 5) * M_2` single-leg flip forcing in the anti-parity positive limit.
-/
theorem paper10_thm1_1_four_quadrant_dichotomy_and_chowla_double_channel
    (M2 P_mm P_mp P_pm P_pp tau_sel : ℝ)
    (hM2 : 0 < M2)
    (_hmm : 0 ≤ P_mm) (_hmp : 0 ≤ P_mp) (hpm : 0 ≤ P_pm) (hpp : 0 ≤ P_pp)
    (htot : P_mm + P_mp + P_pm + P_pp = M2)
    (hsel : tau_sel ≤ -601134 / 1000000)
    (hN0 : P_mm + P_mp = ((1 - tau_sel) / 2) * M2) :
    ((4 / 5) * M2 < P_mm + P_mp ∧ (2 / 5) * M2 < max P_mm P_mp) ∧
    (∀ tau_sh : ℝ, -567 / 1000000 ≤ tau_sh → tau_sh ≤ 567 / 1000000 →
      P_mm + P_pm = ((1 - tau_sh) / 2) * M2 →
        (3 / 10) * M2 < P_mm ∧ (3 / 10) * M2 < P_mp) ∧
    (∀ tau_sh : ℝ, 1 - 567 / 1000000 ≤ tau_sh →
      P_mm + P_pm = ((1 - tau_sh) / 2) * M2 →
        (4 / 5) * M2 < P_mp) := by
  have hselM : ((1 - (-601134 / 1000000)) / 2) * M2 ≤ ((1 - tau_sel) / 2) * M2 :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hM2)
  have hsum : (4 / 5) * M2 < P_mm + P_mp := by linarith
  have hle1 : P_mm ≤ max P_mm P_mp := le_max_left P_mm P_mp
  have hle2 : P_mp ≤ max P_mm P_mp := le_max_right P_mm P_mp
  refine ⟨⟨hsum, by linarith⟩, ?_, ?_⟩
  · intro tau_sh hlo hhi hNsh
    have hsh_loM : ((1 - 567 / 1000000) / 2) * M2 ≤ ((1 - tau_sh) / 2) * M2 :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hM2)
    have hsh_hiM : ((1 - tau_sh) / 2) * M2 ≤ ((1 + 567 / 1000000) / 2) * M2 :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hM2)
    exact ⟨by linarith, by linarith⟩
  · intro tau_sh hanti hNsh
    have hantiM : ((1 - tau_sh) / 2) * M2 ≤ ((567 / 1000000) / 2) * M2 :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hM2)
    linarith

/--
Theorem 1.1(f): Inductive `L`-step Boolean shift-chain dichotomy: starting from `s 0 = -1`, either
every shift `j ≤ L` remains negative or an adjacent negative-to-positive transition occurs.
-/
theorem paper10_thm1_1_l_step_boolean_chain_persistent_or_flip_dichotomy
    (s : ℕ → ℤ)
    (hs0 : s 0 = -1)
    (hs : ∀ j : ℕ, s j = -1 ∨ s j = 1)
    (L : ℕ) :
    (∀ j ≤ L, s j = -1) ∨ (∃ j < L, s j = -1 ∧ s (j + 1) = 1) := by
  induction L with
  | zero =>
    left
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact hs0
  | succ m ih =>
    rcases ih with hall | ⟨j, hj, hflip⟩
    · rcases hs (m + 1) with hneg | hpos
      · left
        intro j hj
        rcases Nat.of_le_succ hj with hjm | rfl
        · exact hall j hjm
        · exact hneg
      · right
        exact ⟨m, Nat.lt_succ_self m, hall m (le_refl m), hpos⟩
    · right
      exact ⟨j, Nat.lt_succ_of_lt hj, hflip⟩

-- ============================================================================
-- Theorem 1.2: Mesoscopic Saddle, Divisor-Aligned Shifts, Bonferroni & Stars
-- ============================================================================

/--
Theorem 1.2(a): Unique mesoscopic shift-exponent saddle `kappa* = 3 / 4`: for all `kappa : ℝ`,
the saving exponent `min (1 - kappa) (kappa - 1 / 2)` is bounded above by `1 / 4` and attains
`1 / 4` if and only if `kappa = 3 / 4` (equivalently `max (kappa - 1) (1 / 2 - kappa) ≥ -1 / 4`
with equality iff `kappa = 3 / 4`), together with the 7-prime odd catalog modulus `4849845`.
-/
theorem paper10_thm1_2_mesoscopic_shift_exponent_unique_saddle_three_quarters
    (kappa : ℝ) :
    (min (1 - kappa) (kappa - 1 / 2) ≤ 1 / 4) ∧
    (min (1 - kappa) (kappa - 1 / 2) = 1 / 4 ↔ kappa = 3 / 4) ∧
    (-1 / 4 ≤ max (kappa - 1) (1 / 2 - kappa)) ∧
    (max (kappa - 1) (1 / 2 - kappa) = -1 / 4 ↔ kappa = 3 / 4) ∧
    (3 * 5 * 7 * 11 * 13 * 17 * 19 = (4849845 : ℕ)) := by
  have hmin_le : min (1 - kappa) (kappa - 1 / 2) ≤ 1 / 4 := by
    have h1 : min (1 - kappa) (kappa - 1 / 2) ≤ 1 - kappa := min_le_left _ _
    have h2 : min (1 - kappa) (kappa - 1 / 2) ≤ kappa - 1 / 2 := min_le_right _ _
    linarith
  have hmin_iff : min (1 - kappa) (kappa - 1 / 2) = 1 / 4 ↔ kappa = 3 / 4 := by
    constructor
    · intro heq
      have h1 : min (1 - kappa) (kappa - 1 / 2) ≤ 1 - kappa := min_le_left _ _
      have h2 : min (1 - kappa) (kappa - 1 / 2) ≤ kappa - 1 / 2 := min_le_right _ _
      linarith
    · rintro rfl
      norm_num
  have hmax_ge : -1 / 4 ≤ max (kappa - 1) (1 / 2 - kappa) := by
    have h1 : kappa - 1 ≤ max (kappa - 1) (1 / 2 - kappa) := le_max_left _ _
    have h2 : 1 / 2 - kappa ≤ max (kappa - 1) (1 / 2 - kappa) := le_max_right _ _
    linarith
  have hmax_iff : max (kappa - 1) (1 / 2 - kappa) = -1 / 4 ↔ kappa = 3 / 4 := by
    constructor
    · intro heq
      have h1 : kappa - 1 ≤ max (kappa - 1) (1 / 2 - kappa) := le_max_left _ _
      have h2 : 1 / 2 - kappa ≤ max (kappa - 1) (1 / 2 - kappa) := le_max_right _ _
      linarith
    · rintro rfl
      norm_num
  exact ⟨hmin_le, hmin_iff, hmax_ge, hmax_iff, by norm_num⟩

/--
Theorem 1.2(b): Divisor-aligned shift `h = 2 * d_X * r` preserves `(2 * d_X)`-coprimality along
both Goldbach legs `m + 2 * d_X * r` and `X - m - 2 * d_X * r`, completely excludes common-factor
polluted points `p ∣ gcd(u, d_X)`, and covers the interior window `[2 * d_X * H_d + 1, X - 2 * d_X * H_d - 1]`.
-/
theorem paper10_thm1_2_divisor_aligned_shift_coprimality_and_pollution_exclusion
    (X dX q_half m r a b p u Hd : ℤ)
    (hX : X = 2 * dX * q_half)
    (hbez : a * m + b * (2 * dX) = 1) :
    (a * (m + 2 * dX * r) + (b - a * r) * (2 * dX) = 1 ∧
      (-a) * (X - m - 2 * dX * r) + (b + a * q_half - a * r) * (2 * dX) = 1) ∧
    (p ∣ dX → p ∣ u → p ∣ (u - 2 * dX * r)) ∧
    (1 ≤ dX → 1 ≤ Hd → 4 * dX * Hd + 1 ≤ u → u ≤ X - 2 * dX * Hd - 1 →
      1 ≤ r → r ≤ Hd →
        2 * dX * Hd + 1 ≤ u - 2 * dX * r ∧ u - 2 * dX * r ≤ X - 2 * dX * Hd - 1) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · calc a * (m + 2 * dX * r) + (b - a * r) * (2 * dX)
        = a * m + b * (2 * dX) := by ring
      _ = 1 := hbez
  · rw [hX]
    calc (-a) * (2 * dX * q_half - m - 2 * dX * r) + (b + a * q_half - a * r) * (2 * dX)
        = a * m + b * (2 * dX) := by ring
      _ = 1 := hbez
  · rintro ⟨qd, hqd⟩ ⟨qu, hqu⟩
    refine ⟨qu - 2 * qd * r, ?_⟩
    rw [hqd, hqu]
    ring
  · intro hdX _ hu_lo hu_hi hr_lo hr_hi
    have hlo : (2 * dX) * 1 ≤ (2 * dX) * r := mul_le_mul_of_nonneg_left hr_lo (by linarith)
    have hhi : (2 * dX) * r ≤ (2 * dX) * Hd := mul_le_mul_of_nonneg_left hr_hi (by linarith)
    exact ⟨by linarith, by linarith⟩

/--
Theorem 1.2(c): `(2 * d_X)`-unit LCM unique shift-index divisibility `L ∣ (r1 - r2)` and exact
mod-3 common-factor `+2 / 3` upward contamination elimination at `X = 6`.
-/
theorem paper10_thm1_2_divisor_aligned_lcm_unique_shift_and_mod3_contamination
    (X u dX r1 r2 L1 L2 L w k : ℤ)
    (hunit : (2 * dX) * w + k * L = 1)
    (hlcm : ∀ z : ℤ, L1 ∣ z → L2 ∣ z → L ∣ z)
    (h1a : L1 ∣ (u - 2 * dX * r1)) (h1b : L1 ∣ (u - 2 * dX * r2))
    (h2a : L2 ∣ (X - u + 2 * dX * r1)) (h2b : L2 ∣ (X - u + 2 * dX * r2)) :
    (L ∣ (r1 - r2)) ∧
    (((-1 : ℝ) + 1 + (-1)) / 3 = -1 / 3 ∧ ((-1 : ℝ) + (-1)) / 2 = -1 ∧
      ((-1 : ℝ) / 3) - (-1) = 2 / 3) := by
  have hd1 : L1 ∣ ((2 * dX) * (r1 - r2)) := by
    rcases h1a with ⟨c1, hc1⟩
    rcases h1b with ⟨c2, hc2⟩
    exact ⟨c2 - c1, by linarith⟩
  have hd2 : L2 ∣ ((2 * dX) * (r1 - r2)) := by
    rcases h2a with ⟨c1, hc1⟩
    rcases h2b with ⟨c2, hc2⟩
    exact ⟨c1 - c2, by linarith⟩
  rcases hlcm ((2 * dX) * (r1 - r2)) hd1 hd2 with ⟨q, hq⟩
  refine ⟨⟨w * q + k * (r1 - r2), ?_⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  calc r1 - r2
      = (r1 - r2) * ((2 * dX) * w + k * L) := by rw [hunit]; ring
    _ = w * ((2 * dX) * (r1 - r2)) + L * (k * (r1 - r2)) := by ring
    _ = w * (L * q) + L * (k * (r1 - r2)) := by rw [hq]
    _ = L * (w * q + k * (r1 - r2)) := by ring

/--
Theorem 1.2(d): Exact weighted Lagrange double-sum variance identity and unconditional weighted
second-moment Cauchy-Schwarz convexity `(∑ w_i * f_i)^2 ≤ (∑ w_i) * (∑ w_i * f_i^2)` over any
`Finset`.
-/
theorem paper10_thm1_2_weighted_support_second_moment_convexity
    {ι : Type*} (T : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) :
    (2 * ((∑ i ∈ T, w i) * (∑ i ∈ T, w i * (f i) ^ 2) - (∑ i ∈ T, w i * f i) ^ 2) =
      ∑ i ∈ T, ∑ j ∈ T, w i * w j * (f i - f j) ^ 2) ∧
    ((∑ i ∈ T, w i * f i) ^ 2 ≤ (∑ i ∈ T, w i) * (∑ i ∈ T, w i * (f i) ^ 2)) := by
  set M0 : ℝ := ∑ i ∈ T, w i
  set S1 : ℝ := ∑ i ∈ T, w i * f i
  set S2 : ℝ := ∑ i ∈ T, w i * (f i) ^ 2
  have hinner : ∀ i ∈ T,
      ∑ j ∈ T, w i * w j * (f i - f j) ^ 2 =
        (w i * (f i) ^ 2) * M0 - (2 * (w i * f i)) * S1 + w i * S2 := by
    intro i _
    calc ∑ j ∈ T, w i * w j * (f i - f j) ^ 2
        = ∑ j ∈ T, (((w i * (f i) ^ 2) * w j - (2 * (w i * f i)) * (w j * f j)) +
              w i * (w j * (f j) ^ 2)) :=
            Finset.sum_congr rfl (fun _ _ => by ring)
      _ = (∑ j ∈ T, ((w i * (f i) ^ 2) * w j - (2 * (w i * f i)) * (w j * f j))) +
            ∑ j ∈ T, w i * (w j * (f j) ^ 2) := by
            rw [Finset.sum_add_distrib]
      _ = (∑ j ∈ T, (w i * (f i) ^ 2) * w j) -
            (∑ j ∈ T, (2 * (w i * f i)) * (w j * f j)) +
            ∑ j ∈ T, w i * (w j * (f j) ^ 2) := by
            rw [Finset.sum_sub_distrib]
      _ = (w i * (f i) ^ 2) * M0 - (2 * (w i * f i)) * S1 + w i * S2 := by
            dsimp only [M0, S1, S2]
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hdbl :
      ∑ i ∈ T, ∑ j ∈ T, w i * w j * (f i - f j) ^ 2 =
        2 * (M0 * S2 - S1 ^ 2) := by
    calc ∑ i ∈ T, ∑ j ∈ T, w i * w j * (f i - f j) ^ 2
        = ∑ i ∈ T, (((w i * (f i) ^ 2) * M0 - (w i * f i) * (2 * S1)) + w i * S2) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [hinner i hi]
            ring
      _ = (∑ i ∈ T, ((w i * (f i) ^ 2) * M0 - (w i * f i) * (2 * S1))) +
            ∑ i ∈ T, w i * S2 := by
            rw [Finset.sum_add_distrib]
      _ = S2 * M0 - S1 * (2 * S1) + M0 * S2 := by
            dsimp only [M0, S1, S2]
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      _ = 2 * (M0 * S2 - S1 ^ 2) := by ring
  have hnn : 0 ≤ ∑ i ∈ T, ∑ j ∈ T, w i * w j * (f i - f j) ^ 2 := by
    refine Finset.sum_nonneg ?_
    intro i hi
    refine Finset.sum_nonneg ?_
    intro j hj
    exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  exact ⟨hdbl.symm, by linarith⟩

/--
Theorem 1.2(e): Positive-support refined multi-shift second-moment convexity: for non-negative
weights `w i ≥ 0` and non-negative hit counts `n i ≥ 0`,
`(∑_{i ∈ S} w i * n i)^2 ≤ (∑_{i ∈ S : n i > 0} w i) * (∑_{i ∈ S} w i * (n i)^2)`.
-/
theorem paper10_thm1_2_positive_support_refined_second_moment_convexity
    {ι : Type*} (S : Finset ι) (w n : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hn : ∀ i ∈ S, 0 ≤ n i) :
    (∑ i ∈ S, w i * n i) ^ 2 ≤
      (∑ i ∈ S.filter (fun i => 0 < n i), w i) * (∑ i ∈ S, w i * (n i) ^ 2) := by
  let T := S.filter (fun i => 0 < n i)
  have hwT : ∀ i ∈ T, 0 ≤ w i := fun i hi => hw i (Finset.mem_of_mem_filter i hi)
  have hcsT := (paper10_thm1_2_weighted_support_second_moment_convexity T w n hwT).2
  have hS1_eq : ∑ i ∈ S, w i * n i = ∑ i ∈ T, w i * n i := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun i => 0 < n i)
      (fun i => w i * n i)).symm
    have hzero : ∑ i ∈ S.filter (fun i => ¬ (0 < n i)), w i * n i = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
      have hnot : ¬ (0 < n i) := (Finset.mem_filter.mp hi).2
      have hni0 : n i = 0 := le_antisymm (not_lt.mp hnot) (hn i hiS)
      rw [hni0, mul_zero]
    dsimp only [T]
    linarith
  have hS2_le : ∑ i ∈ T, w i * (n i) ^ 2 ≤ ∑ i ∈ S, w i * (n i) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) ?_
    intro i hiS _
    exact mul_nonneg (hw i hiS) (sq_nonneg _)
  have hWT_nn : 0 ≤ ∑ i ∈ T, w i := Finset.sum_nonneg hwT
  have hmul : (∑ i ∈ T, w i) * (∑ i ∈ T, w i * (n i) ^ 2) ≤
      (∑ i ∈ T, w i) * (∑ i ∈ S, w i * (n i) ^ 2) :=
    mul_le_mul_of_nonneg_left hS2_le hWT_nn
  rw [hS1_eq]
  exact le_trans hcsT hmul

/--
Theorem 1.2(f): Distinct-shift-pair off-diagonal overlap formula
`K_r * avg_P^2 - N_0 * avg_P ≤ N_0 * (K_r - 1) * off_avg` and nonempty `Finset` average pigeonhole
existence of a concrete shift pair attaining the average overlap floor.
-/
theorem paper10_thm1_2_distinct_shift_off_diagonal_overlap_and_pigeonhole
    {α : Type*} (K_r N0 avg_P S_off off_avg L : ℝ) (P : Finset α) (f : α → ℝ)
    (hK : 0 < K_r)
    (hcs : (K_r * avg_P) ^ 2 ≤ N0 * (K_r * avg_P + S_off))
    (hoff : S_off = K_r * (K_r - 1) * off_avg) :
    (K_r * avg_P * (K_r * avg_P - N0) ≤ N0 * S_off) ∧
    (K_r * avg_P ^ 2 - N0 * avg_P ≤ N0 * (K_r - 1) * off_avg) ∧
    (P.Nonempty → (P.card : ℝ) * L ≤ ∑ x ∈ P, f x → ∃ x ∈ P, L ≤ f x) := by
  have h1 : K_r * avg_P * (K_r * avg_P - N0) ≤ N0 * S_off := by linarith
  have h2 : K_r * avg_P ^ 2 - N0 * avg_P ≤ N0 * (K_r - 1) * off_avg := by
    rw [hoff] at h1
    have hmul : K_r * (K_r * avg_P ^ 2 - N0 * avg_P) ≤ K_r * (N0 * (K_r - 1) * off_avg) := by
      linarith
    exact le_of_mul_le_mul_left hmul hK
  refine ⟨h1, h2, ?_⟩
  intro hne havg
  by_contra hall
  push_neg at hall
  have hlt : ∑ x ∈ P, f x < ∑ _x ∈ P, L :=
    Finset.sum_lt_sum_of_nonempty hne (fun x hx => hall x hx)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

/--
Theorem 1.2(g): `K = 4` breakthrough across the `1 / 3` Bonferroni density barrier at density
`3 / 10 < 1 / 3` (`3 * (3 / 10) - 2 = -11 / 10 < 0`, forcing `off_avg > (1 / 50) * M_2`),
mesoscopic `K ≥ 100` `> (2 / 25) * M_2 = 8%` triple-negative overlap, and full-support `K ≥ 100`
`> (6 / 25) * M_2 = 24%` shifted-negative overlap.
-/
theorem paper10_thm1_2_four_shifts_break_bonferroni_and_mesoscopic_eight_percent
    (K_r N0 M2 avg_P off_avg4 off_avgK avg_neg off_full : ℝ)
    (hN0_pos : 0 < N0) (hN0_hi : N0 ≤ M2)
    (havg : (3 / 10) * M2 < avg_P)
    (hb4 : 4 * avg_P ^ 2 - N0 * avg_P ≤ N0 * 3 * off_avg4) :
    (3 * ((3 : ℝ) / 10) - 2 = -11 / 10 ∧ (-11 : ℝ) / 10 < 0 ∧ (1 / 50) * M2 < off_avg4) ∧
    (100 ≤ K_r → K_r * avg_P ^ 2 - N0 * avg_P ≤ N0 * (K_r - 1) * off_avgK →
      (2 / 25) * M2 < off_avgK) ∧
    (100 ≤ K_r → (499 / 1000) * M2 ≤ avg_neg →
      K_r * avg_neg ^ 2 - M2 * avg_neg ≤ M2 * (K_r - 1) * off_full →
        (6 / 25) * M2 < off_full) := by
  have hM2_pos : 0 < M2 := lt_of_lt_of_le hN0_pos hN0_hi
  set e := M2 - N0
  set d := avg_P - (3 / 10) * M2
  have he : 0 ≤ e := by dsimp only [e]; linarith
  have hd : 0 < d := by dsimp only [d]; linarith
  have hN0_nn : 0 ≤ N0 := le_of_lt hN0_pos
  have hid4 :
      (4 * avg_P ^ 2 - N0 * avg_P) - (1 / 50) * M2 * N0 * 3 =
        (9 / 25) * (N0 * e) + (7 / 5) * (N0 * d) + (9 / 25) * e ^ 2 +
          (12 / 5) * (e * d) + 4 * d ^ 2 := by
    dsimp only [e, d]
    ring
  have h4_pos : 0 < (4 * avg_P ^ 2 - N0 * avg_P) - (1 / 50) * M2 * N0 * 3 := by
    rw [hid4]
    have t1 : 0 ≤ (9 / 25) * (N0 * e) := mul_nonneg (by norm_num) (mul_nonneg hN0_nn he)
    have t2 : 0 < (7 / 5) * (N0 * d) := mul_pos (by norm_num) (mul_pos hN0_pos hd)
    have t3 : 0 ≤ (9 / 25) * e ^ 2 := mul_nonneg (by norm_num) (sq_nonneg e)
    have t4 : 0 ≤ (12 / 5) * (e * d) := mul_nonneg (by norm_num) (mul_nonneg he (le_of_lt hd))
    have t5 : 0 < 4 * d ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hd)
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (add_nonneg (add_nonneg t1 (le_of_lt t2)) t3) t4) t5
  have h4_lt : ((1 / 50) * M2) * (N0 * 3) < off_avg4 * (N0 * 3) := by linarith
  have hden4 : 0 < N0 * 3 := by linarith
  refine ⟨⟨by norm_num, by norm_num, lt_of_mul_lt_mul_right h4_lt (le_of_lt hden4)⟩, ?_, ?_⟩
  · intro hK hbK
    set k := K_r - 100
    have hk : 0 ≤ k := by dsimp only [k]; linarith
    have hidK :
        (K_r * avg_P ^ 2 - N0 * avg_P) - (2 / 25) * M2 * N0 * (K_r - 1) =
          ((78 + k) / 100) * N0 ^ 2 + ((978 + 10 * k) / 100) * (N0 * e) +
            ((295 + 3 * k) / 5) * (N0 * d) + (9 * (100 + k) / 100) * e ^ 2 +
            (3 * (100 + k) / 5) * (e * d) + (100 + k) * d ^ 2 := by
      dsimp only [k, e, d]
      ring
    have hK_pos : 0 < (K_r * avg_P ^ 2 - N0 * avg_P) - (2 / 25) * M2 * N0 * (K_r - 1) := by
      rw [hidK]
      have u1 : 0 < ((78 + k) / 100) * N0 ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hN0_pos)
      have u2 : 0 ≤ ((978 + 10 * k) / 100) * (N0 * e) :=
        mul_nonneg (by linarith) (mul_nonneg hN0_nn he)
      have u3 : 0 ≤ ((295 + 3 * k) / 5) * (N0 * d) :=
        mul_nonneg (by linarith) (mul_nonneg hN0_nn (le_of_lt hd))
      have u4 : 0 ≤ (9 * (100 + k) / 100) * e ^ 2 := mul_nonneg (by linarith) (sq_nonneg e)
      have u5 : 0 ≤ (3 * (100 + k) / 5) * (e * d) :=
        mul_nonneg (by linarith) (mul_nonneg he (le_of_lt hd))
      have u6 : 0 ≤ (100 + k) * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg d)
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg
            (add_pos_of_pos_of_nonneg
              (add_pos_of_pos_of_nonneg u1 u2) u3) u4) u5) u6
    have hden : 0 < N0 * (K_r - 1) := mul_pos hN0_pos (by linarith)
    have hltK : ((2 / 25) * M2) * (N0 * (K_r - 1)) < off_avgK * (N0 * (K_r - 1)) := by linarith
    exact lt_of_mul_lt_mul_right hltK (le_of_lt hden)
  · intro hK hneg hbfull
    set k := K_r - 100
    set dn := avg_neg - (499 / 1000) * M2
    have hk : 0 ≤ k := by dsimp only [k]; linarith
    have hdn : 0 ≤ dn := by dsimp only [dn]; linarith
    have hidF :
        (K_r * avg_neg ^ 2 - M2 * avg_neg) - (6 / 25) * M2 * M2 * (K_r - 1) =
          ((641100 + 9001 * k) / 1000000) * M2 ^ 2 +
            ((98800 + 998 * k) / 1000) * (M2 * dn) + (100 + k) * dn ^ 2 := by
      dsimp only [k, dn]
      ring
    have hF_pos : 0 < (K_r * avg_neg ^ 2 - M2 * avg_neg) - (6 / 25) * M2 * M2 * (K_r - 1) := by
      rw [hidF]
      have v1 : 0 < ((641100 + 9001 * k) / 1000000) * M2 ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_pos hM2_pos)
      have v2 : 0 ≤ ((98800 + 998 * k) / 1000) * (M2 * dn) :=
        mul_nonneg (by linarith) (mul_nonneg (le_of_lt hM2_pos) hdn)
      have v3 : 0 ≤ (100 + k) * dn ^ 2 := mul_nonneg (by linarith) (sq_nonneg dn)
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg v1 v2) v3
    have hden : 0 < M2 * (K_r - 1) := mul_pos hM2_pos (by linarith)
    have hltF : ((6 / 25) * M2) * (M2 * (K_r - 1)) < off_full * (M2 * (K_r - 1)) := by linarith
    exact lt_of_mul_lt_mul_right hltF (le_of_lt hden)

/--
Theorem 1.2(h): `Finset` binary-partition weighted hit-sum upper bound and reverse-Markov
high-multiplicity star-cluster lower bound `avg_P - theta * N_0 ≤ (1 - theta) * M_high`.
-/
theorem paper10_thm1_2_reverse_markov_finset_partition_and_star_lower_bound
    {ι : Type*} (S : Finset ι) (w H_hit ind : ι → ℝ)
    (K_hi K_lo K_r theta N0 M_high M_low avg_P : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hpt : ∀ i ∈ S, H_hit i ≤ K_hi * ind i + K_lo * (1 - ind i)) :
    (∑ i ∈ S, w i * H_hit i ≤
      K_hi * (∑ i ∈ S, w i * ind i) + K_lo * ((∑ i ∈ S, w i) - (∑ i ∈ S, w i * ind i))) ∧
    (0 < K_r → N0 = M_high + M_low →
      K_r * avg_P ≤ K_r * M_high + (theta * K_r) * M_low →
        avg_P - theta * N0 ≤ (1 - theta) * M_high) := by
  have h1 :
      ∑ i ∈ S, w i * H_hit i ≤
        ∑ i ∈ S, w i * (K_hi * ind i + K_lo * (1 - ind i)) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact mul_le_mul_of_nonneg_left (hpt i hi) (hw i hi)
  have h2 :
      ∑ i ∈ S, w i * (K_hi * ind i + K_lo * (1 - ind i)) =
        K_hi * (∑ i ∈ S, w i * ind i) + K_lo * ((∑ i ∈ S, w i) - (∑ i ∈ S, w i * ind i)) := by
    calc ∑ i ∈ S, w i * (K_hi * ind i + K_lo * (1 - ind i))
        = ∑ i ∈ S, (K_hi * (w i * ind i) + (K_lo * w i - K_lo * (w i * ind i))) :=
            Finset.sum_congr rfl (fun _ _ => by ring)
      _ = K_hi * (∑ i ∈ S, w i * ind i) +
            (K_lo * (∑ i ∈ S, w i) - K_lo * (∑ i ∈ S, w i * ind i)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = K_hi * (∑ i ∈ S, w i * ind i) + K_lo * ((∑ i ∈ S, w i) - (∑ i ∈ S, w i * ind i)) := by
            ring
  refine ⟨by linarith, ?_⟩
  intro hK hN0 hub
  rw [hN0]
  have hmul : K_r * (avg_P - theta * (M_high + M_low)) ≤ K_r * ((1 - theta) * M_high) := by
    linarith
  exact le_of_mul_le_mul_left hmul hK

/--
Theorem 1.2(i): Binary-Chowla-regime mesoscopic negative star-cluster forcing: `> (1 / 8) * M_2 = 12.5%`
carries `≥ 1 / 5` negative star density and `> (1 / 15) * M_2` carries `≥ 1 / 4` negative star density.
-/
theorem paper10_thm1_2_chowla_mesoscopic_star_clusters_one_eighth_and_one_fifteenth
    (M2 N0 avg_P M_fifth M_quarter : ℝ)
    (_hM2 : 0 < M2) (hN0 : N0 ≤ M2)
    (havg : (3 / 10) * M2 < avg_P)
    (hrm5 : avg_P - (1 / 5) * N0 ≤ (4 / 5) * M_fifth)
    (hrm4 : avg_P - (1 / 4) * N0 ≤ (3 / 4) * M_quarter) :
    ((1 / 8) * M2 < M_fifth) ∧ ((1 / 15) * M2 < M_quarter) := by
  exact ⟨by linarith, by linarith⟩

/--
Theorem 1.2(j): All-parameter `> (1 / 5) * M_2 = 20%` quarter-star dichotomy (independent of any
Chowla hypothesis) and anti-parity limit `> (3 / 4) * M_2 = 75%` one-fifth flip-star forcing.
-/
theorem paper10_thm1_2_all_parameter_quarter_star_dichotomy_and_antiparity_star
    (M2 N0 avg_mm avg_mp M_q_mm M_q_mp M_f5 : ℝ)
    (_hM2 : 0 < M2) (hN0 : N0 ≤ M2)
    (hsum : (4 / 5) * M2 < avg_mm + avg_mp)
    (hmm : avg_mm - (1 / 4) * N0 ≤ (3 / 4) * M_q_mm)
    (hmp : avg_mp - (1 / 4) * N0 ≤ (3 / 4) * M_q_mp) :
    (((1 / 5) * M2 < M_q_mm) ∨ ((1 / 5) * M2 < M_q_mp)) ∧
    ((4 / 5) * M2 < avg_mp → avg_mp - (1 / 5) * N0 ≤ (4 / 5) * M_f5 → (3 / 4) * M2 < M_f5) := by
  refine ⟨?_, fun _ _ => by linarith⟩
  by_contra hneither
  push_neg at hneither
  linarith [hneither.1, hneither.2]

end GoldbachZfcReduction
