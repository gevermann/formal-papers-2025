module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghai Huo, Guangbin Ren, Irene Sabadini,
   "Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition",
   arXiv:2512.04707 (v1), https://arxiv.org/abs/2512.04707. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2512_04707.Basic

/-!
# Real Part Operator and Tensor Decomposition of Octonionic Bimodules

This module formalizes Proposition 2.3 of Qinghai Huo, Guangbin Ren, and Irene Sabadini,
*Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition* (`arXiv:2512.04707v1`),
establishing the equality of the associative real part `Re M` and the commutative center
`mathscr{Z}(M)`, the explicit projection formula
`Re m = (5/12) m - (1/12) ∑_{i=1}^7 (e_i ▹ m) ◃ e_i`, and the canonical `𝕆`-bimodule tensor
decomposition `M ≃ Re M ⊗_ℝ 𝕆`.

## Main declarations

- `Papers.«arxiv-2512.04707».reSubmodule`, `commCenterSubmodule`: the real part `Re M` and
  commutative center `mathscr{Z}(M)` of an `𝕆`-bimodule `M`, proved equal in
  `reSubmodule_eq_commCenterSubmodule`.
- `Papers.«arxiv-2512.04707».reProj`: the explicit `ℝ`-linear projection onto `Re M`.
- `Papers.«arxiv-2512.04707».instOctBimoduleTensorProduct`: the canonical `𝕆`-bimodule structure
  on `N ⊗[ℝ] DivisionOctonionReal`.
- `Papers.«arxiv-2512.04707».octBimoduleTensorEquiv`: the canonical `𝕆`-bimodule isomorphism
  `reSubmodule M ⊗[ℝ] DivisionOctonionReal ≃ₗ[ℝ] M`.
-/

public section

namespace Papers.arxiv_2512_04707

open TauCeti
open scoped TensorProduct

section ModuleBasic

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

section BimoduleBasic
variable [OctBimodule M]

/-! ### Proposition 2.3: Real Part, Center, Projection Formula & Tensor Decomposition -/

variable (M) in
/-- The real part `Re M := {m ∈ M | ∀ p q ∈ 𝕆, [p, q, m] = 0}` (`251103Oselfadjoint.tex:336`). -/
def reSubmodule : Submodule ℝ M where
  carrier := {m : M | ∀ p q : DivisionOctonionReal, leftAssoc p q m = 0}
  add_mem' {x y} hx hy p q := by
    simp [leftAssoc_def, octSMulLeft_add_right, sub_eq_zero.mp (hx p q), sub_eq_zero.mp (hy p q)]
  zero_mem' p q := by simp [leftAssoc_def]
  smul_mem' r {x} hx p q := by
    simp [leftAssoc_def, sub_eq_zero.mp (hx p q)]

@[simp]
theorem mem_reSubmodule_iff {m : M} :
    m ∈ reSubmodule M ↔ ∀ p q : DivisionOctonionReal, leftAssoc p q m = 0 := Iff.rfl

variable (M) in
/-- The commutative center `mathscr{Z}(M) := {m ∈ M | ∀ p ∈ 𝕆, p ▹ m = m ◃ p}`
(`251103Oselfadjoint.tex:340`). -/
def commCenterSubmodule : Submodule ℝ M where
  carrier := {m : M | ∀ p : DivisionOctonionReal, p ▹ m = m ◃ p}
  add_mem' {x y} hx hy p := by simp [hx p, hy p]
  zero_mem' p := by simp
  smul_mem' r {x} hx p := by simp [hx p]

@[simp]
theorem mem_commCenterSubmodule_iff {m : M} :
    m ∈ commCenterSubmodule M ↔ ∀ p : DivisionOctonionReal, p ▹ m = m ◃ p := Iff.rfl

private theorem fano_triad_spec :
    let e := octBasis
    (e 2 * e 4 = e 6 ∧ e 4 * e 7 = e 3 ∧ e 7 * e 2 = e 5 ∧
      e 2 * e 3 = e 1 ∧ e 4 * e 5 = e 1 ∧ e 7 * e 6 = e 1 ∧ e 6 * e 7 = -e 1) ∧
    (e 3 * e 4 = e 7 ∧ e 4 * e 5 = e 1 ∧ e 5 * e 3 = e 6 ∧
      e 3 * e 1 = e 2 ∧ e 4 * e 6 = e 2 ∧ e 5 * e 7 = e 2 ∧ e 7 * e 5 = -e 2) ∧
    (e 1 * e 4 = e 5 ∧ e 4 * e 6 = e 2 ∧ e 6 * e 1 = e 7 ∧
      e 1 * e 2 = e 3 ∧ e 4 * e 7 = e 3 ∧ e 6 * e 5 = e 3 ∧ e 5 * e 6 = -e 3) ∧
    (e 5 * e 7 = e 2 ∧ e 7 * e 6 = e 1 ∧ e 6 * e 5 = e 3 ∧
      e 5 * e 1 = e 4 ∧ e 7 * e 3 = e 4 ∧ e 6 * e 2 = e 4 ∧ e 2 * e 6 = -e 4) ∧
    (e 1 * e 7 = e 6 ∧ e 7 * e 3 = e 4 ∧ e 3 * e 1 = e 2 ∧
      e 1 * e 4 = e 5 ∧ e 7 * e 2 = e 5 ∧ e 3 * e 6 = e 5 ∧ e 6 * e 3 = -e 5) ∧
    (e 1 * e 2 = e 3 ∧ e 2 * e 5 = e 7 ∧ e 5 * e 1 = e 4 ∧
      e 1 * e 7 = e 6 ∧ e 2 * e 4 = e 6 ∧ e 5 * e 3 = e 6 ∧ e 3 * e 5 = -e 6) ∧
    (e 2 * e 3 = e 1 ∧ e 3 * e 6 = e 5 ∧ e 6 * e 2 = e 4 ∧
      e 2 * e 5 = e 7 ∧ e 3 * e 4 = e 7 ∧ e 6 * e 1 = e 7 ∧ e 1 * e 6 = -e 7) := by
  rcases octBasis_mul_fano with ⟨f123, f145, f176, f246, f257, f347, f365⟩
  have r123 := octBasis_fano_line_rels (i := 0) (j := 1) (k := 2) f123
  have r145 := octBasis_fano_line_rels (i := 0) (j := 3) (k := 4) f145
  have r176 := octBasis_fano_line_rels (i := 0) (j := 6) (k := 5) f176
  have r246 := octBasis_fano_line_rels (i := 1) (j := 3) (k := 5) f246
  have r257 := octBasis_fano_line_rels (i := 1) (j := 4) (k := 6) f257
  have r347 := octBasis_fano_line_rels (i := 2) (j := 3) (k := 6) f347
  have r365 := octBasis_fano_line_rels (i := 2) (j := 5) (k := 4) f365
  exact ⟨⟨f246, r347.2.2.2.2, r257.2.2.1, r123.2.2.2.2, r145.2.2.2.2, r176.2.2.2.2, r176.2.2.2.1⟩,
    ⟨f347, r145.2.2.2.2, r365.2.2.1, r123.2.2.1, r246.2.2.2.2, r257.2.2.2.2, r257.2.2.2.1⟩,
    ⟨f145, r246.2.2.2.2, r176.2.2.1, f123, r347.2.2.2.2, r365.2.2.2.2, r365.2.2.2.1⟩,
    ⟨r257.2.2.2.2, r176.2.2.2.2, r365.2.2.2.2, r145.2.2.1, r347.2.2.1, r246.2.2.1, r246.2.1⟩,
    ⟨f176, r347.2.2.1, r123.2.2.1, f145, r257.2.2.1, f365, r365.1⟩,
    ⟨f123, f257, r145.2.2.1, f176, f246, r365.2.2.1, r365.2.1⟩,
    ⟨r123.2.2.2.2, f365, r246.2.2.1, f257, f347, r176.2.2.1, r176.2.1⟩⟩

private theorem associator_fano_triad {p a b c ab bc ca : DivisionOctonionReal}
    (hab : a * b = ab) (hbc : b * c = bc) (habc : ab * c = -p) (ha_bc : a * bc = p)
    (hca : c * a = ca) :
    associator a b c = (-2 : ℝ) • p ∧
    ∀ x : M, leftAssoc a bc x + leftAssoc b ca x + leftAssoc c ab x =
      (2 : ℝ) • (p ▹ x - x ◃ p) := by
  have hassoc : associator a b c = (-2 : ℝ) • p := by
    rw [associator_apply, hab, hbc, habc, ha_bc]
    have h2 : (-2 : ℝ) = -(2 : ℝ) := by norm_num
    rw [h2, neg_smul, two_smul]
    abel
  refine ⟨hassoc, fun x ↦ ?_⟩
  have hk := kleinfeld_octBimodule a b c x
  rw [hbc, hca, hab, hassoc, octSMulRight_smul_right, octSMulLeft_smul_left] at hk
  rw [hk]
  have h2 : (-2 : ℝ) = -(2 : ℝ) := by norm_num
  rw [h2, neg_smul, neg_smul, smul_sub]
  abel

/-- Proposition 2.3(1) (`251103Oselfadjoint.tex:340`, `\label{prop:real_part}`):
`Re M = mathscr{Z}(M)` for every `𝕆`-bimodule `M`. -/
theorem reSubmodule_eq_commCenterSubmodule :
    reSubmodule M = commCenterSubmodule M := by
  ext m
  simp only [mem_reSubmodule_iff, mem_commCenterSubmodule_iff]
  constructor
  · intro hm p
    have hcomm_assoc : ∀ a b c : DivisionOctonionReal,
        associator a b c ▹ m = m ◃ associator a b c := by
      intro a b c
      have hk := kleinfeld_octBimodule a b c m
      rw [hm a (b * c), hm b (c * a), hm c (a * b), add_zero, add_zero] at hk
      exact (sub_eq_zero.mp hk.symm).symm
    have he_succ : ∀ k : Fin 7, octBasis k.succ ▹ m = m ◃ octBasis k.succ := by
      rcases fano_triad_spec with ⟨t1, t2, t3, t4, t5, t6, t7⟩
      intro k
      have h2eq : ∀ {q a b c : DivisionOctonionReal}, associator a b c = (-2 : ℝ) • q →
          q ▹ m = m ◃ q := by
        intro q a b c ha
        have hc := hcomm_assoc a b c
        rw [ha, octSMulLeft_smul_left, octSMulRight_smul_right] at hc
        exact smul_right_injective M (by norm_num : (-2 : ℝ) ≠ 0) hc
      fin_cases k
      · exact h2eq (associator_fano_triad (M := M) t1.1 t1.2.1 t1.2.2.2.2.2.2 t1.2.2.2.1 t1.2.2.1).1
      · exact h2eq (associator_fano_triad (M := M) t2.1 t2.2.1 t2.2.2.2.2.2.2 t2.2.2.2.1 t2.2.2.1).1
      · exact h2eq (associator_fano_triad (M := M) t3.1 t3.2.1 t3.2.2.2.2.2.2 t3.2.2.2.1 t3.2.2.1).1
      · exact h2eq (associator_fano_triad (M := M) t4.1 t4.2.1 t4.2.2.2.2.2.2 t4.2.2.2.1 t4.2.2.1).1
      · exact h2eq (associator_fano_triad (M := M) t5.1 t5.2.1 t5.2.2.2.2.2.2 t5.2.2.2.1 t5.2.2.1).1
      · exact h2eq (associator_fano_triad (M := M) t6.1 t6.2.1 t6.2.2.2.2.2.2 t6.2.2.2.1 t6.2.2.1).1
      · exact h2eq (associator_fano_triad (M := M) t7.1 t7.2.1 t7.2.2.2.2.2.2 t7.2.2.2.1 t7.2.2.1).1
    rw [oct_eq_sum_octBasis p, Fin.sum_univ_succ]
    simp only [octBasis_zero, star_one, mul_one, map_add, map_sum, LinearMap.add_apply,
      LinearMap.sum_apply, octSMulLeft_smul_left, octSMulRight_smul_right, octSMulLeft_one,
      octSMulRight_one, he_succ]
  · intro hm p q
    have hdiff : midAssoc p m q - leftAssoc p q m = rightAssoc m p q := by
      simp only [midAssoc_def, leftAssoc_def, rightAssoc_def, hm p, hm q, hm (p * q)]
      abel
    rw [midAssoc_eq_neg_leftAssoc, ← leftAssoc_eq_rightAssoc] at hdiff
    have h3 : (3 : ℝ) • leftAssoc p q m = 0 := by
      have : (3 : ℝ) • leftAssoc p q m =
          leftAssoc p q m - (-leftAssoc p q m - leftAssoc p q m) := by
        have h3s : (3 : ℝ) = 1 + 1 + 1 := by norm_num
        rw [h3s, add_smul, add_smul, one_smul]; abel
      rw [this, hdiff, sub_self]
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

theorem mem_reSubmodule_iff_comm {m : M} :
    m ∈ reSubmodule M ↔ ∀ p : DivisionOctonionReal, p ▹ m = m ◃ p := by
  rw [reSubmodule_eq_commCenterSubmodule, mem_commCenterSubmodule_iff]

theorem rightAssoc_eq_zero_of_mem_reSubmodule {m : M} (hm : m ∈ reSubmodule M)
    (p q : DivisionOctonionReal) : rightAssoc m p q = 0 := by
  rw [← leftAssoc_eq_rightAssoc]
  exact hm p q

theorem midAssoc_eq_zero_of_mem_reSubmodule {m : M} (hm : m ∈ reSubmodule M)
    (p q : DivisionOctonionReal) : midAssoc p m q = 0 := by
  rw [midAssoc_eq_neg_leftAssoc, hm p q, neg_zero]

/-- The real part projection `Re : M →ₗ[ℝ] M` defined by Proposition 2.3(3)
(`251103Oselfadjoint.tex:344-345`, `\label{eq:real_part_formula}`):
`Re m = (5/12) m - (1/12) ∑_{i=1}^7 (e_i ▹ m) ◃ e_i`. -/
noncomputable def reProj : M →ₗ[ℝ] M where
  toFun m := (5 / 12 : ℝ) • m -
    (1 / 12 : ℝ) • ∑ i : Fin 7, (octBasis i.succ ▹ m) ◃ octBasis i.succ
  map_add' x y := by
    simp only [octSMulLeft_add_right, octSMulRight_add_left, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' r x := by
    simp only [octSMulLeft_smul_right, octSMulRight_smul_left, ← Finset.smul_sum, RingHom.id_apply,
      smul_sub, smul_comm r]

theorem reProj_eq_formula (m : M) :
    reProj m = (5 / 12 : ℝ) • m -
      (1 / 12 : ℝ) • ∑ i : Fin 7, (octBasis i.succ ▹ m) ◃ octBasis i.succ := by
  rfl

private theorem anticomm_octSMulLeft {a b : DivisionOctonionReal} (hab : a * b = -(b * a))
    (w : M) : a ▹ (b ▹ w) = -(b ▹ (a ▹ w)) := by
  have hs : leftAssoc a b w + leftAssoc b a w = 0 := by
    rw [leftAssoc_swap a b w, neg_add_cancel]
  rw [leftAssoc_def, leftAssoc_def, hab, octSMulLeft_neg_left] at hs
  calc a ▹ (b ▹ w)
      = -(b ▹ (a ▹ w)) -
          (-((b * a) ▹ w) - a ▹ (b ▹ w) + ((b * a) ▹ w - b ▹ (a ▹ w))) := by abel
    _ = -(b ▹ (a ▹ w)) := by rw [hs, sub_zero]

private theorem quat_self_comm {p : DivisionOctonionReal} (hp : p * p = -1) (x : M) :
    p ▹ ((p ▹ x) ◃ p) - ((p ▹ x) ◃ p) ◃ p = p ▹ x - x ◃ p := by
  have h1 : p ▹ ((p ▹ x) ◃ p) = -(x ◃ p) := by
    rw [← octBimodule_flex p (p ▹ x), octSMulLeft_self, hp, octSMulLeft_neg_left,
      octSMulLeft_one, octSMulRight_neg_left]
  have h2 : ((p ▹ x) ◃ p) ◃ p = -(p ▹ x) := by
    rw [octSMulRight_self, hp, octSMulRight_neg_right, octSMulRight_one]
  rw [h1, h2]
  abel

private theorem quat_pair_comm {p u v : DivisionOctonionReal}
    (hu : u * u = -1) (hv : v * v = -1) (huv : u * v = p) (hvu : v * u = -p)
    (hpu : p * u = v) (hup : u * p = -v) (hpv : p * v = -u) (hvp : v * p = u) (x : M) :
    (p ▹ ((u ▹ x) ◃ u) - ((u ▹ x) ◃ u) ◃ p) +
      (p ▹ ((v ▹ x) ◃ v) - ((v ▹ x) ◃ v) ◃ p) = (2 : ℝ) • leftAssoc u v x := by
  have single : ∀ {q w : DivisionOctonionReal} (hq : q * q = -1) (hpq : p * q = w)
      (hqp : q * p = -w),
      p ▹ ((q ▹ x) ◃ q) - ((q ▹ x) ◃ q) ◃ p =
        (2 : ℝ) • (p ▹ x) + x ◃ p + (2 : ℝ) • (w ▹ (q ▹ x)) +
          (w ▹ x) ◃ q + (q ▹ x) ◃ w + (x ◃ w) ◃ q := by
    intro q w hq hpq hqp
    have hl1 : p ▹ ((q ▹ x) ◃ q) = (p ▹ (q ▹ x)) ◃ q + leftAssoc p q (q ▹ x) := by
      calc p ▹ ((q ▹ x) ◃ q)
          = (p ▹ (q ▹ x)) ◃ q - midAssoc p (q ▹ x) q := by rw [midAssoc_def]; abel
        _ = (p ▹ (q ▹ x)) ◃ q + leftAssoc p q (q ▹ x) := by
          rw [midAssoc_eq_neg_leftAssoc, sub_neg_eq_add]
    have hl2 : (p ▹ (q ▹ x)) ◃ q = (w ▹ x) ◃ q + x ◃ p + (x ◃ w) ◃ q := by
      have hr : p ▹ (q ▹ x) = w ▹ x - rightAssoc x p q := by
        rw [← leftAssoc_eq_rightAssoc, leftAssoc_def, hpq]; abel
      rw [hr, octSMulRight_sub_left, rightAssoc_def, octSMulRight_sub_left, octSMulRight_self, hq,
        octSMulRight_neg_right, octSMulRight_one, hpq]
      abel
    have hl3 : leftAssoc p q (q ▹ x) = w ▹ (q ▹ x) + p ▹ x := by
      rw [leftAssoc_def, hpq, octSMulLeft_self q x, hq, octSMulLeft_neg_left, octSMulLeft_one,
        octSMulLeft_neg_right]
      abel
    have hr1 : ((q ▹ x) ◃ q) ◃ p = -((q ▹ x) ◃ w) + leftAssoc q p (q ▹ x) := by
      calc ((q ▹ x) ◃ q) ◃ p
          = (q ▹ x) ◃ (q * p) + rightAssoc (q ▹ x) q p := by rw [rightAssoc_def]; abel
        _ = -((q ▹ x) ◃ w) + leftAssoc q p (q ▹ x) := by
          rw [hqp, octSMulRight_neg_right, leftAssoc_eq_rightAssoc]
    have hr2 : leftAssoc q p (q ▹ x) = -(w ▹ (q ▹ x)) - p ▹ x := by
      have hac : p ▹ (q ▹ x) = -(q ▹ (p ▹ x)) :=
        anticomm_octSMulLeft (by rw [hpq, hqp, neg_neg]) x
      rw [leftAssoc_def, hqp, octSMulLeft_neg_left, hac, octSMulLeft_neg_right,
        octSMulLeft_self q (p ▹ x), hq, octSMulLeft_neg_left, octSMulLeft_one]
      abel
    rw [hl1, hl2, hl3, hr1, hr2]
    simp only [two_smul]
    abel
  have h_u := single hu hpu hup
  have h_v := single hv hpv (by rw [hvp, neg_neg])
  have h_vu_uv : (x ◃ v) ◃ u - (x ◃ u) ◃ v = -((2 : ℝ) • (x ◃ p)) - (2 : ℝ) • leftAssoc u v x := by
    have hr1 : (x ◃ v) ◃ u = -(x ◃ p) - leftAssoc u v x := by
      calc (x ◃ v) ◃ u = x ◃ (v * u) + rightAssoc x v u := by rw [rightAssoc_def]; abel
        _ = -(x ◃ p) - leftAssoc u v x := by
          rw [hvu, octSMulRight_neg_right, rightAssoc_swap, ← leftAssoc_eq_rightAssoc,
            sub_eq_add_neg]
    have hr2 : (x ◃ u) ◃ v = x ◃ p + leftAssoc u v x := by
      calc (x ◃ u) ◃ v = x ◃ (u * v) + rightAssoc x u v := by rw [rightAssoc_def]; abel
        _ = x ◃ p + leftAssoc u v x := by rw [huv, leftAssoc_eq_rightAssoc]
    rw [hr1, hr2, two_smul, two_smul]
    abel
  have h_w : v ▹ (u ▹ x) = -(u ▹ (v ▹ x)) := anticomm_octSMulLeft (by rw [hvu, huv]) x
  rw [h_u, h_v]
  simp only [octSMulLeft_neg_left, octSMulRight_neg_left, octSMulRight_neg_right, h_w]
  calc
    ((2 : ℝ) • (p ▹ x) + x ◃ p + (2 : ℝ) • -(u ▹ (v ▹ x)) + (v ▹ x) ◃ u + (u ▹ x) ◃ v +
        (x ◃ v) ◃ u) +
      ((2 : ℝ) • (p ▹ x) + x ◃ p + (2 : ℝ) • -(u ▹ (v ▹ x)) + -((u ▹ x) ◃ v) + -((v ▹ x) ◃ u) +
        -((x ◃ u) ◃ v))
      = (2 : ℝ) • (p ▹ x - u ▹ (v ▹ x)) + (2 : ℝ) • (p ▹ x - u ▹ (v ▹ x)) +
          (2 : ℝ) • (x ◃ p) + ((x ◃ v) ◃ u - (x ◃ u) ◃ v) := by
        simp only [two_smul, smul_neg, smul_sub]; abel
    _ = (2 : ℝ) • leftAssoc u v x := by
        rw [h_vu_uv, leftAssoc_def, huv]
        simp only [two_smul]
        abel

private theorem quat_pair_recon {p u v : DivisionOctonionReal}
    (hp : p * p = -1) (hu : u * u = -1) (hv : v * v = -1)
    (huv : u * v = p) (hvu : v * u = -p) (hup : u * p = -v) (hvp : v * p = u)
    (hpu : p * u = v) (hpv : p * v = -u) (m : M) :
    u ▹ ((p ▹ (u ▹ m)) ◃ p) + v ▹ ((p ▹ (v ▹ m)) ◃ p) =
      (2 : ℝ) • ((p ▹ m) ◃ p) + (2 : ℝ) • leftAssoc u v (p ▹ m) := by
  have single : ∀ {q w : DivisionOctonionReal} (hq : q * q = -1) (hqp : q * p = -w)
      (hpq : p * q = w),
      q ▹ ((p ▹ (q ▹ m)) ◃ p) = (p ▹ m) ◃ p - q ▹ (w ▹ (p ▹ m)) - m := by
    intro q w hq hqp hpq
    have hac : p ▹ (q ▹ m) = -(q ▹ (p ▹ m)) :=
      anticomm_octSMulLeft (by rw [hpq, hqp, neg_neg]) m
    have hqp_m : (q ▹ (p ▹ m)) ◃ p = q ▹ ((p ▹ m) ◃ p) + w ▹ (p ▹ m) - q ▹ m := by
      calc (q ▹ (p ▹ m)) ◃ p
          = q ▹ ((p ▹ m) ◃ p) + midAssoc q (p ▹ m) p := by rw [midAssoc_def]; abel
        _ = q ▹ ((p ▹ m) ◃ p) - leftAssoc q p (p ▹ m) := by
          rw [midAssoc_eq_neg_leftAssoc, sub_eq_add_neg]
        _ = q ▹ ((p ▹ m) ◃ p) + w ▹ (p ▹ m) - q ▹ m := by
          rw [leftAssoc_def, hqp, octSMulLeft_neg_left, octSMulLeft_self p m, hp,
            octSMulLeft_neg_left, octSMulLeft_one, octSMulLeft_neg_right]
          abel
    rw [hac, octSMulRight_neg_left, hqp_m, octSMulLeft_neg_right, octSMulLeft_sub_right,
      octSMulLeft_add_right, octSMulLeft_self q ((p ▹ m) ◃ p), octSMulLeft_self q m, hq,
      octSMulLeft_neg_left, octSMulLeft_one, octSMulLeft_neg_left, octSMulLeft_one]
    abel
  have h1 := single hu hup hpu
  have h2 := single hv (by rw [hvp, neg_neg]) hpv
  have hvu_pm : v ▹ ((-u) ▹ (p ▹ m)) = u ▹ (v ▹ (p ▹ m)) := by
    rw [octSMulLeft_neg_left, octSMulLeft_neg_right,
      anticomm_octSMulLeft (by rw [hvu, huv]) (p ▹ m), neg_neg]
  rw [h1, h2, hvu_pm]
  have huv_pm : -(u ▹ (v ▹ (p ▹ m))) = leftAssoc u v (p ▹ m) + m := by
    rw [leftAssoc_def, huv, octSMulLeft_self p m, hp, octSMulLeft_neg_left, octSMulLeft_one]
    abel
  calc
    ((p ▹ m) ◃ p - u ▹ (v ▹ (p ▹ m)) - m) + ((p ▹ m) ◃ p - u ▹ (v ▹ (p ▹ m)) - m)
      = (2 : ℝ) • ((p ▹ m) ◃ p) + (2 : ℝ) • -(u ▹ (v ▹ (p ▹ m))) - (2 : ℝ) • m := by
        simp only [two_smul]; abel
    _ = (2 : ℝ) • ((p ▹ m) ◃ p) + (2 : ℝ) • leftAssoc u v (p ▹ m) := by
        rw [huv_pm, smul_add]; abel

private theorem triad_sum_identities {k a b c bc ca ab : Fin 7}
    (hab : octBasis a.succ * octBasis b.succ = octBasis ab.succ)
    (hbc : octBasis b.succ * octBasis c.succ = octBasis bc.succ)
    (hca : octBasis c.succ * octBasis a.succ = octBasis ca.succ)
    (ha_bc : octBasis a.succ * octBasis bc.succ = octBasis k.succ)
    (hb_ca : octBasis b.succ * octBasis ca.succ = octBasis k.succ)
    (hc_ab : octBasis c.succ * octBasis ab.succ = octBasis k.succ)
    (hab_c : octBasis ab.succ * octBasis c.succ = -octBasis k.succ)
    (hperm : ∀ F : Fin 7 → M,
      ∑ i : Fin 7, F i = F k + (F a + F bc) + (F b + F ca) + (F c + F ab)) (m : M) :
    (octBasis k.succ ▹ (∑ i : Fin 7, (octBasis i.succ ▹ m) ◃ octBasis i.succ) -
      (∑ i : Fin 7, (octBasis i.succ ▹ m) ◃ octBasis i.succ) ◃ octBasis k.succ =
        (5 : ℝ) • (octBasis k.succ ▹ m - m ◃ octBasis k.succ)) ∧
    (∑ j : Fin 7, octBasis j.succ ▹ ((octBasis k.succ ▹ (octBasis j.succ ▹ m)) ◃ octBasis k.succ) =
      (octBasis k.succ ▹ m) ◃ octBasis k.succ - (4 : ℝ) • m) := by
  have r1 := octBasis_fano_line_rels ha_bc
  have r2 := octBasis_fano_line_rels hb_ca
  have r3 := octBasis_fano_line_rels hc_ab
  have htriad := (associator_fano_triad (M := M) hab hbc hab_c ha_bc hca).2
  constructor
  · have hmap_r : ∀ s : Fin 7 → M,
        (∑ i : Fin 7, s i) ◃ octBasis k.succ = ∑ i : Fin 7, s i ◃ octBasis k.succ :=
      fun s ↦ map_sum (RightOctModule.octSMulRight.flip (octBasis k.succ)) s Finset.univ
    rw [map_sum, hmap_r, ← Finset.sum_sub_distrib, hperm]
    have c0 := quat_self_comm (octBasis_succ_sq k) m
    have c1 := quat_pair_comm (octBasis_succ_sq a) (octBasis_succ_sq bc) ha_bc r1.1
      r1.2.2.1 r1.2.1 r1.2.2.2.1 r1.2.2.2.2 m
    have c2 := quat_pair_comm (octBasis_succ_sq b) (octBasis_succ_sq ca) hb_ca r2.1
      r2.2.2.1 r2.2.1 r2.2.2.2.1 r2.2.2.2.2 m
    have c3 := quat_pair_comm (octBasis_succ_sq c) (octBasis_succ_sq ab) hc_ab r3.1
      r3.2.2.1 r3.2.1 r3.2.2.2.1 r3.2.2.2.2 m
    rw [c0, c1, c2, c3]
    have hsum : (2 : ℝ) • leftAssoc (octBasis a.succ) (octBasis bc.succ) m +
        (2 : ℝ) • leftAssoc (octBasis b.succ) (octBasis ca.succ) m +
        (2 : ℝ) • leftAssoc (octBasis c.succ) (octBasis ab.succ) m =
        (4 : ℝ) • (octBasis k.succ ▹ m - m ◃ octBasis k.succ) := by
      have := congr_arg ((2 : ℝ) • ·) (htriad m)
      rw [smul_add, smul_add, smul_smul] at this
      norm_num at this
      exact this
    have h5 : (5 : ℝ) • (octBasis k.succ ▹ m - m ◃ octBasis k.succ) =
        (octBasis k.succ ▹ m - m ◃ octBasis k.succ) +
          (4 : ℝ) • (octBasis k.succ ▹ m - m ◃ octBasis k.succ) := by
      have : (5 : ℝ) = 1 + 4 := by norm_num
      rw [this, add_smul, one_smul]
    rw [h5, ← hsum]
    abel
  · rw [hperm]
    have d0 : octBasis k.succ ▹ ((octBasis k.succ ▹ (octBasis k.succ ▹ m)) ◃ octBasis k.succ) =
        -((octBasis k.succ ▹ m) ◃ octBasis k.succ) := by
      rw [octSMulLeft_self (octBasis k.succ) m, octBasis_succ_sq, octSMulLeft_neg_left,
        octSMulLeft_one, octSMulRight_neg_left, octSMulLeft_neg_right, octBimodule_flex]
    have d1 := quat_pair_recon (octBasis_succ_sq k) (octBasis_succ_sq a) (octBasis_succ_sq bc)
      ha_bc r1.1 r1.2.1 r1.2.2.2.2 r1.2.2.1 r1.2.2.2.1 m
    have d2 := quat_pair_recon (octBasis_succ_sq k) (octBasis_succ_sq b) (octBasis_succ_sq ca)
      hb_ca r2.1 r2.2.1 r2.2.2.2.2 r2.2.2.1 r2.2.2.2.1 m
    have d3 := quat_pair_recon (octBasis_succ_sq k) (octBasis_succ_sq c) (octBasis_succ_sq ab)
      hc_ab r3.1 r3.2.1 r3.2.2.2.2 r3.2.2.1 r3.2.2.2.1 m
    rw [d0, d1, d2, d3]
    have hsum : (2 : ℝ) • leftAssoc (octBasis a.succ) (octBasis bc.succ) (octBasis k.succ ▹ m) +
        (2 : ℝ) • leftAssoc (octBasis b.succ) (octBasis ca.succ) (octBasis k.succ ▹ m) +
        (2 : ℝ) • leftAssoc (octBasis c.succ) (octBasis ab.succ) (octBasis k.succ ▹ m) =
        -((4 : ℝ) • m) - (4 : ℝ) • ((octBasis k.succ ▹ m) ◃ octBasis k.succ) := by
      have := congr_arg ((2 : ℝ) • ·) (htriad (octBasis k.succ ▹ m))
      rw [smul_add, smul_add, smul_smul, octSMulLeft_self (octBasis k.succ) m, octBasis_succ_sq,
        octSMulLeft_neg_left, octSMulLeft_one] at this
      norm_num at this
      rw [this, smul_sub, smul_neg]
    calc
      -((octBasis k.succ ▹ m) ◃ octBasis k.succ) +
        ((2 : ℝ) • ((octBasis k.succ ▹ m) ◃ octBasis k.succ) +
          (2 : ℝ) • leftAssoc (octBasis a.succ) (octBasis bc.succ) (octBasis k.succ ▹ m)) +
        ((2 : ℝ) • ((octBasis k.succ ▹ m) ◃ octBasis k.succ) +
          (2 : ℝ) • leftAssoc (octBasis b.succ) (octBasis ca.succ) (octBasis k.succ ▹ m)) +
        ((2 : ℝ) • ((octBasis k.succ ▹ m) ◃ octBasis k.succ) +
          (2 : ℝ) • leftAssoc (octBasis c.succ) (octBasis ab.succ) (octBasis k.succ ▹ m))
        = (-(1 : ℝ) + 2 + 2 + 2) • ((octBasis k.succ ▹ m) ◃ octBasis k.succ) +
            ((2 : ℝ) • leftAssoc (octBasis a.succ) (octBasis bc.succ) (octBasis k.succ ▹ m) +
              (2 : ℝ) • leftAssoc (octBasis b.succ) (octBasis ca.succ) (octBasis k.succ ▹ m) +
              (2 : ℝ) • leftAssoc (octBasis c.succ) (octBasis ab.succ) (octBasis k.succ ▹ m)) := by
          simp only [add_smul, neg_smul, one_smul]; abel
      _ = (octBasis k.succ ▹ m) ◃ octBasis k.succ - (4 : ℝ) • m := by
          rw [hsum]
          have h54 : (-(1 : ℝ) + 2 + 2 + 2) = 1 + 4 := by norm_num
          rw [h54, add_smul, one_smul]
          abel

private theorem all_k_sum_identities (k : Fin 7) (m : M) :
    (octBasis k.succ ▹ (∑ i : Fin 7, (octBasis i.succ ▹ m) ◃ octBasis i.succ) -
      (∑ i : Fin 7, (octBasis i.succ ▹ m) ◃ octBasis i.succ) ◃ octBasis k.succ =
        (5 : ℝ) • (octBasis k.succ ▹ m - m ◃ octBasis k.succ)) ∧
    (∑ j : Fin 7, octBasis j.succ ▹ ((octBasis k.succ ▹ (octBasis j.succ ▹ m)) ◃ octBasis k.succ) =
      (octBasis k.succ ▹ m) ◃ octBasis k.succ - (4 : ℝ) • m) := by
  rcases fano_triad_spec with ⟨t1, t2, t3, t4, t5, t6, t7⟩
  fin_cases k
  · exact triad_sum_identities (k := 0) (a := 1) (b := 3) (c := 6) (bc := 2) (ca := 4) (ab := 5)
      t1.1 t1.2.1 t1.2.2.1 t1.2.2.2.1 t1.2.2.2.2.1 t1.2.2.2.2.2.1 t1.2.2.2.2.2.2
      (fun F ↦ by rw [Fin.sum_univ_seven]; abel) m
  · exact triad_sum_identities (k := 1) (a := 2) (b := 3) (c := 4) (bc := 0) (ca := 5) (ab := 6)
      t2.1 t2.2.1 t2.2.2.1 t2.2.2.2.1 t2.2.2.2.2.1 t2.2.2.2.2.2.1 t2.2.2.2.2.2.2
      (fun F ↦ by rw [Fin.sum_univ_seven]; abel) m
  · exact triad_sum_identities (k := 2) (a := 0) (b := 3) (c := 5) (bc := 1) (ca := 6) (ab := 4)
      t3.1 t3.2.1 t3.2.2.1 t3.2.2.2.1 t3.2.2.2.2.1 t3.2.2.2.2.2.1 t3.2.2.2.2.2.2
      (fun F ↦ by rw [Fin.sum_univ_seven]; abel) m
  · exact triad_sum_identities (k := 3) (a := 4) (b := 6) (c := 5) (bc := 0) (ca := 2) (ab := 1)
      t4.1 t4.2.1 t4.2.2.1 t4.2.2.2.1 t4.2.2.2.2.1 t4.2.2.2.2.2.1 t4.2.2.2.2.2.2
      (fun F ↦ by rw [Fin.sum_univ_seven]; abel) m
  · exact triad_sum_identities (k := 4) (a := 0) (b := 6) (c := 2) (bc := 3) (ca := 1) (ab := 5)
      t5.1 t5.2.1 t5.2.2.1 t5.2.2.2.1 t5.2.2.2.2.1 t5.2.2.2.2.2.1 t5.2.2.2.2.2.2
      (fun F ↦ by rw [Fin.sum_univ_seven]; abel) m
  · exact triad_sum_identities (k := 5) (a := 0) (b := 1) (c := 4) (bc := 6) (ca := 3) (ab := 2)
      t6.1 t6.2.1 t6.2.2.1 t6.2.2.2.1 t6.2.2.2.2.1 t6.2.2.2.2.2.1 t6.2.2.2.2.2.2
      (fun F ↦ by rw [Fin.sum_univ_seven]; abel) m
  · exact triad_sum_identities (k := 6) (a := 1) (b := 2) (c := 5) (bc := 4) (ca := 3) (ab := 0)
      t7.1 t7.2.1 t7.2.2.1 t7.2.2.2.1 t7.2.2.2.2.1 t7.2.2.2.2.2.1 t7.2.2.2.2.2.2
      (fun F ↦ by rw [Fin.sum_univ_seven]; abel) m

/-- Proposition 2.3 (`251103Oselfadjoint.tex:338-346`): `reProj m ∈ Re M` for every `m ∈ M`. -/
theorem reProj_mem (m : M) : reProj m ∈ reSubmodule M := by
  rw [mem_reSubmodule_iff_comm]
  intro p
  have hk : ∀ k : Fin 7, octBasis k.succ ▹ reProj m = reProj m ◃ octBasis k.succ := by
    intro k
    apply sub_eq_zero.mp
    rw [reProj_eq_formula, octSMulLeft_sub_right, octSMulRight_sub_left, octSMulLeft_smul_right,
      octSMulLeft_smul_right, octSMulRight_smul_left, octSMulRight_smul_left]
    have hs := (all_k_sum_identities k m).1
    calc
      (5 / 12 : ℝ) • (octBasis k.succ ▹ m) -
          (1 / 12 : ℝ) • (octBasis k.succ ▹ ∑ i : Fin 7, (octBasis i.succ ▹ m) ◃ octBasis i.succ) -
        ((5 / 12 : ℝ) • (m ◃ octBasis k.succ) -
          (1 / 12 : ℝ) • ((∑ i : Fin 7, (octBasis i.succ ▹ m) ◃ octBasis i.succ) ◃ octBasis k.succ))
        = (5 / 12 : ℝ) • (octBasis k.succ ▹ m - m ◃ octBasis k.succ) -
            (1 / 12 : ℝ) •
              (octBasis k.succ ▹ (∑ i : Fin 7, (octBasis i.succ ▹ m) ◃ octBasis i.succ) -
                (∑ i : Fin 7, (octBasis i.succ ▹ m) ◃ octBasis i.succ) ◃ octBasis k.succ) := by
          simp only [smul_sub]; abel
      _ = 0 := by
          rw [hs, smul_smul]
          norm_num
  rw [oct_eq_sum_octBasis p, Fin.sum_univ_succ]
  simp only [octBasis_zero, star_one, mul_one, map_add, map_sum, LinearMap.add_apply,
    LinearMap.sum_apply, octSMulLeft_smul_left, octSMulRight_smul_right, octSMulLeft_one,
    octSMulRight_one, hk]

/-- `reProj` fixes every element of `Re M`. -/
theorem reProj_eq_self_of_mem {m : M} (hm : m ∈ reSubmodule M) : reProj m = m := by
  have hc := mem_reSubmodule_iff_comm.mp hm
  rw [reProj_eq_formula]
  have hsum : ∑ i : Fin 7, (octBasis i.succ ▹ m) ◃ octBasis i.succ = (-7 : ℝ) • m := by
    have hterm : ∀ i : Fin 7, (octBasis i.succ ▹ m) ◃ octBasis i.succ = -m := by
      intro i
      rw [hc (octBasis i.succ), octSMulRight_self, octBasis_succ_sq, octSMulRight_neg_right,
        octSMulRight_one]
    simp only [hterm, Fin.sum_univ_seven]
    have h7 : (-7 : ℝ) • m = -(m + m + m + m + m + m + m) := by
      have : (-7 : ℝ) = -(1 + 1 + 1 + 1 + 1 + 1 + 1) := by norm_num
      rw [this, neg_smul]
      simp only [add_smul, one_smul]
    rw [h7]; abel
  rw [hsum, smul_smul, sub_eq_add_neg, ← neg_smul, ← add_smul]
  norm_num

@[simp]
theorem reProj_idempotent (m : M) : reProj (reProj m) = reProj m :=
  reProj_eq_self_of_mem (reProj_mem m)

theorem reProj_octSMulLeft_succ_of_mem {u : M} (hu : u ∈ reSubmodule M) (j : Fin 7) :
    reProj (octBasis j.succ ▹ u) = 0 := by
  have hc := mem_reSubmodule_iff_comm.mp hu
  rw [reProj_eq_formula]
  have hterm : ∀ i : Fin 7, (octBasis i.succ ▹ (octBasis j.succ ▹ u)) ◃ octBasis i.succ =
      if i = j then -(octBasis j.succ ▹ u) else octBasis j.succ ▹ u := by
    intro i
    split_ifs with hij
    · subst hij
      rw [octSMulLeft_self, octBasis_succ_sq, octSMulLeft_neg_left, octSMulLeft_one,
        octSMulRight_neg_left, ← hc]
    · have hl : octBasis i.succ ▹ (octBasis j.succ ▹ u) =
          (octBasis i.succ * octBasis j.succ) ▹ u :=
        (sub_eq_zero.mp (hu (octBasis i.succ) (octBasis j.succ))).symm
      rw [hl, hc, sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu _ _),
        octBasis_succ_anticomm hij, neg_mul, CayleyDickson.right_alternative, octBasis_succ_sq,
        mul_neg, mul_one, neg_neg, ← hc]
  have hsum : ∑ i : Fin 7, (octBasis i.succ ▹ (octBasis j.succ ▹ u)) ◃ octBasis i.succ =
      (5 : ℝ) • (octBasis j.succ ▹ u) := by
    simp only [hterm]
    have h5 : (5 : ℝ) • (octBasis j.succ ▹ u) =
        (octBasis j.succ ▹ u) + (octBasis j.succ ▹ u) + (octBasis j.succ ▹ u) +
        (octBasis j.succ ▹ u) + (octBasis j.succ ▹ u) := by
      have : (5 : ℝ) = 1 + 1 + 1 + 1 + 1 := by norm_num
      simp only [this, add_smul, one_smul]
    rw [h5, Fin.sum_univ_seven]
    fin_cases j <;> simp
  rw [hsum, smul_smul]
  norm_num

theorem reProj_octSMulRight_of_mem {u : M} (hu : u ∈ reSubmodule M) (p : DivisionOctonionReal) :
    reProj (u ◃ p) = octRe p • u := by
  have hc := mem_reSubmodule_iff_comm.mp hu
  rw [← hc p]
  conv_lhs => rw [oct_eq_sum_octBasis p]
  rw [Fin.sum_univ_succ]
  simp only [octBasis_zero, star_one, mul_one, map_add, map_sum, map_smul, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, octSMulLeft_one, reProj_eq_self_of_mem hu,
    reProj_octSMulLeft_succ_of_mem hu, smul_zero, Finset.sum_const_zero, add_zero]

theorem reProj_octSMulLeft_of_mem {u : M} (hu : u ∈ reSubmodule M) (p : DivisionOctonionReal) :
    reProj (p ▹ u) = octRe p • u := by
  rw [mem_reSubmodule_iff_comm.mp hu, reProj_octSMulRight_of_mem hu]

/-- Basis decomposition `m = ∑_{j=0}^7 e_j ▹ Re(\overline{e_j} ▹ m)` in any `𝕆`-bimodule `M`. -/
theorem eq_sum_octBasis_reProj (m : M) :
    m = ∑ j : Fin 8, octBasis j ▹ reProj (star (octBasis j) ▹ m) := by
  rw [Fin.sum_univ_succ]
  simp only [octBasis_zero, star_one, octSMulLeft_one]
  have hneg_sum : (∑ j : Fin 7, octBasis j.succ ▹ reProj (star (octBasis j.succ) ▹ m)) =
      -∑ j : Fin 7, octBasis j.succ ▹ reProj (octBasis j.succ ▹ m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_octBasis_succ, octSMulLeft_neg_left, map_neg, octSMulLeft_neg_right]
  rw [hneg_sum, ← sub_eq_add_neg]
  have hexp : ∀ j : Fin 7, octBasis j.succ ▹ reProj (octBasis j.succ ▹ m) =
      (-5 / 12 : ℝ) • m - (1 / 12 : ℝ) • ∑ k : Fin 7,
        octBasis j.succ ▹ ((octBasis k.succ ▹ (octBasis j.succ ▹ m)) ◃ octBasis k.succ) := by
    intro j
    rw [reProj_eq_formula, octSMulLeft_sub_right, octSMulLeft_smul_right, octSMulLeft_smul_right,
      octSMulLeft_self (octBasis j.succ) m, octBasis_succ_sq, octSMulLeft_neg_left,
      octSMulLeft_one, map_sum, smul_neg, ← neg_smul]
    norm_num
  simp only [hexp, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hk_sum : ∀ k : Fin 7,
      ∑ j : Fin 7, octBasis j.succ ▹ ((octBasis k.succ ▹ (octBasis j.succ ▹ m)) ◃ octBasis k.succ) =
        (octBasis k.succ ▹ m) ◃ octBasis k.succ - (4 : ℝ) • m :=
    fun k ↦ (all_k_sum_identities k m).2
  simp only [hk_sum, Finset.sum_sub_distrib]
  have hsum7 : (∑ _ : Fin 7, m) = (7 : ℝ) • m := by
    rw [Fin.sum_univ_seven]
    have h7 : (7 : ℝ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
    rw [h7]; simp only [add_smul, one_smul]
  have hconst7 : (∑ _ : Fin 7, (4 : ℝ) • m) = (28 : ℝ) • m := by
    rw [← Finset.smul_sum, hsum7, smul_smul]; norm_num
  rw [hsum7, hconst7, smul_smul, smul_sub, smul_smul, reProj_eq_formula]
  set S := ∑ k : Fin 7, (octBasis k.succ ▹ m) ◃ octBasis k.succ
  have hcoef : ((5 / 12 : ℝ) - (-5 / 12 : ℝ) * 7 - (1 / 12 : ℝ) * 28) = 1 := by norm_num
  calc
    m = ((5 / 12 : ℝ) - (-5 / 12 : ℝ) * 7 - (1 / 12 : ℝ) * 28) • m +
          (-((1 / 12 : ℝ) • S) + (1 / 12 : ℝ) • S) := by
        rw [hcoef, one_smul, neg_add_cancel, add_zero]
    _ = (5 / 12 : ℝ) • m - (1 / 12 : ℝ) • S +
          -((-5 / 12 * 7 : ℝ) • m + -((1 / 12 : ℝ) • S - (1 / 12 * 28 : ℝ) • m)) := by
        simp only [sub_smul]
        abel

/-- Right-side basis decomposition `m = ∑_{j=0}^7 Re(m ◃ \overline{e_j}) ◃ e_j`. -/
theorem eq_sum_reProj_octBasis (m : M) :
    m = ∑ j : Fin 8, reProj (m ◃ star (octBasis j)) ◃ octBasis j := by
  have hcomm_re : ∀ p : DivisionOctonionReal, reProj (p ▹ m) = reProj (m ◃ p) := by
    intro p
    conv_lhs => rw [eq_sum_octBasis_reProj m]
    conv_rhs => rw [eq_sum_octBasis_reProj m]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set u := reProj (star (octBasis j) ▹ m)
    have hu : u ∈ reSubmodule M := reProj_mem _
    have hc := mem_reSubmodule_iff_comm.mp hu
    have hl : p ▹ (octBasis j ▹ u) = (p * octBasis j) ▹ u :=
      (sub_eq_zero.mp (hu p (octBasis j))).symm
    have hr : (octBasis j ▹ u) ◃ p = u ◃ (octBasis j * p) := by
      rw [hc (octBasis j)]
      exact sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu (octBasis j) p)
    rw [hl, hr, reProj_octSMulLeft_of_mem hu, reProj_octSMulRight_of_mem hu, octRe_mul_comm]
  conv_lhs => rw [eq_sum_octBasis_reProj m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mem_reSubmodule_iff_comm.mp (reProj_mem _), hcomm_re]

theorem reProj_octSMulLeft_eq_octSMulRight (p : DivisionOctonionReal) (m : M) :
    reProj (p ▹ m) = reProj (m ◃ p) := by
  conv_lhs => rw [eq_sum_reProj_octBasis m]
  conv_rhs => rw [eq_sum_reProj_octBasis m]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set u := reProj (m ◃ star (octBasis j))
  have hu : u ∈ reSubmodule M := reProj_mem _
  have hc := mem_reSubmodule_iff_comm.mp hu
  have hl : p ▹ (u ◃ octBasis j) = u ◃ (p * octBasis j) := by
    rw [← sub_eq_zero.mp (midAssoc_eq_zero_of_mem_reSubmodule hu p (octBasis j)), hc p,
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu p (octBasis j))]
  have hr : (u ◃ octBasis j) ◃ p = u ◃ (octBasis j * p) :=
    sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu (octBasis j) p)
  rw [hl, hr, reProj_octSMulRight_of_mem hu, reProj_octSMulRight_of_mem hu, octRe_mul_comm]

@[simp]
theorem reProj_rightAssoc (m : M) (p q : DivisionOctonionReal) :
    reProj (rightAssoc m p q) = 0 := by
  conv_lhs => rw [eq_sum_reProj_octBasis m]
  simp only [rightAssoc_def, map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib, map_sub]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  set u := reProj (m ◃ star (octBasis j))
  have hu : u ∈ reSubmodule M := reProj_mem _
  have h1 : ((u ◃ octBasis j) ◃ p) ◃ q = u ◃ (octBasis j * p * q) := by
    rw [sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu (octBasis j) p),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu (octBasis j * p) q)]
  have h2 : (u ◃ octBasis j) ◃ (p * q) = u ◃ (octBasis j * (p * q)) :=
    sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu (octBasis j) (p * q))
  rw [h1, h2, reProj_octSMulRight_of_mem hu, reProj_octSMulRight_of_mem hu, octRe_mul_assoc,
    sub_self]

@[simp]
theorem reProj_leftAssoc (p q : DivisionOctonionReal) (m : M) :
    reProj (leftAssoc p q m) = 0 := by
  rw [leftAssoc_eq_rightAssoc, reProj_rightAssoc]

@[simp]
theorem reProj_midAssoc (p : DivisionOctonionReal) (m : M) (q : DivisionOctonionReal) :
    reProj (midAssoc p m q) = 0 := by
  rw [midAssoc_eq_neg_leftAssoc, map_neg, reProj_leftAssoc, neg_zero]

@[simp]
theorem reProj_oct_eq (x : DivisionOctonionReal) :
    reProj x = octRe x • (1 : DivisionOctonionReal) := by
  have h1 : (1 : DivisionOctonionReal) ∈ reSubmodule DivisionOctonionReal := by
    intro p q; simp [associator_apply]
  conv_lhs => rw [oct_eq_sum_octBasis x]
  rw [Fin.sum_univ_succ, map_add, map_sum]
  simp only [octBasis_zero, star_one, mul_one, map_smul]
  have h0 : reProj (1 : DivisionOctonionReal) = 1 := reProj_eq_self_of_mem h1
  have hs : ∀ i : Fin 7, reProj (octBasis i.succ) = 0 := by
    intro i
    simpa using reProj_octSMulLeft_succ_of_mem h1 i
  simp [h0, hs]

end BimoduleBasic

end ModuleBasic

/-! ### Tensor Product `𝕆`-Bimodule & Proposition 2.3(2) -/

section TensorBimodule

variable (N : Type*) [AddCommGroup N] [Module ℝ N]

/-- Right `𝕆`-action on `N ⊗[ℝ] DivisionOctonionReal` via the second tensor factor. -/
noncomputable def tensorOctRight :
    (N ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] DivisionOctonionReal →ₗ[ℝ]
      (N ⊗[ℝ] DivisionOctonionReal) :=
  LinearMap.flip
    { toFun p := LinearMap.lTensor N ((LinearMap.mul ℝ DivisionOctonionReal).flip p)
      map_add' p q := TensorProduct.ext' fun n x ↦ by simp [LinearMap.lTensor_tmul]
      map_smul' r p := TensorProduct.ext' fun n x ↦ by simp [LinearMap.lTensor_tmul] }

/-- Left `𝕆`-action on `N ⊗[ℝ] DivisionOctonionReal` via the second tensor factor. -/
noncomputable def tensorOctLeft :
    DivisionOctonionReal →ₗ[ℝ] (N ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ]
      (N ⊗[ℝ] DivisionOctonionReal) :=
  { toFun p := LinearMap.lTensor N (LinearMap.mul ℝ DivisionOctonionReal p)
    map_add' p q := TensorProduct.ext' fun n x ↦ by simp [LinearMap.lTensor_tmul]
    map_smul' r p := TensorProduct.ext' fun n x ↦ by simp [LinearMap.lTensor_tmul] }

/-- Canonical `𝕆`-bimodule structure on `N ⊗[ℝ] DivisionOctonionReal` for any `ℝ`-vector
space `N`. -/
noncomputable instance instOctBimoduleTensorProduct :
    OctBimodule (N ⊗[ℝ] DivisionOctonionReal) where
  octSMulRight := tensorOctRight N
  octSMulRight_one z := by
    have h : (tensorOctRight N).flip 1 = LinearMap.id :=
      TensorProduct.ext' fun n x ↦ by simp [tensorOctRight]
    exact DFunLike.congr_fun h z
  rightAssoc_swap z p q := by
    let L : (N ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] (N ⊗[ℝ] DivisionOctonionReal) :=
      ((tensorOctRight N).flip q).comp ((tensorOctRight N).flip p) -
        (tensorOctRight N).flip (p * q)
    let R : (N ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] (N ⊗[ℝ] DivisionOctonionReal) :=
      -(((tensorOctRight N).flip p).comp ((tensorOctRight N).flip q) -
        (tensorOctRight N).flip (q * p))
    have hLR : L = R := TensorProduct.ext' fun n x ↦ by
      simp only [L, R, tensorOctRight, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.neg_apply, LinearMap.flip_flip, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.lTensor_tmul, LinearMap.flip_apply, LinearMap.mul_apply']
      rw [← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_neg,
        ← associator_apply, ← associator_apply, associator_swap_right]
    exact DFunLike.congr_fun hLR z
  octSMulLeft := tensorOctLeft N
  octSMulLeft_one z := by
    have h : tensorOctLeft N 1 = LinearMap.id :=
      TensorProduct.ext' fun n x ↦ by simp [tensorOctLeft]
    exact DFunLike.congr_fun h z
  leftAssoc_swap p q z := by
    let L : (N ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] (N ⊗[ℝ] DivisionOctonionReal) :=
      tensorOctLeft N (p * q) - (tensorOctLeft N p).comp (tensorOctLeft N q)
    let R : (N ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] (N ⊗[ℝ] DivisionOctonionReal) :=
      -(tensorOctLeft N (q * p) - (tensorOctLeft N q).comp (tensorOctLeft N p))
    have hLR : L = R := TensorProduct.ext' fun n x ↦ by
      simp only [L, R, tensorOctLeft, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.lTensor_tmul,
        LinearMap.mul_apply']
      rw [← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_neg,
        ← associator_apply, ← associator_apply, associator_swap_left]
    exact DFunLike.congr_fun hLR z
  leftAssoc_eq_midAssoc p q z := by
    let L : (N ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] (N ⊗[ℝ] DivisionOctonionReal) :=
      tensorOctLeft N (p * q) - (tensorOctLeft N p).comp (tensorOctLeft N q)
    let R : (N ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] (N ⊗[ℝ] DivisionOctonionReal) :=
      ((tensorOctRight N).flip p).comp (tensorOctLeft N q) -
        (tensorOctLeft N q).comp ((tensorOctRight N).flip p)
    have hLR : L = R := TensorProduct.ext' fun n x ↦ by
      simp only [L, R, tensorOctLeft, tensorOctRight, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.flip_flip, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.lTensor_tmul,
        LinearMap.flip_apply, LinearMap.mul_apply']
      rw [← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub,
        ← associator_apply, ← associator_apply, associator_cycle_left p q x]
    exact DFunLike.congr_fun hLR z
  midAssoc_eq_rightAssoc q z p := by
    let L : (N ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] (N ⊗[ℝ] DivisionOctonionReal) :=
      ((tensorOctRight N).flip p).comp (tensorOctLeft N q) -
        (tensorOctLeft N q).comp ((tensorOctRight N).flip p)
    let R : (N ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] (N ⊗[ℝ] DivisionOctonionReal) :=
      ((tensorOctRight N).flip q).comp ((tensorOctRight N).flip p) -
        (tensorOctRight N).flip (p * q)
    have hLR : L = R := TensorProduct.ext' fun n x ↦ by
      simp only [L, R, tensorOctLeft, tensorOctRight, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.flip_flip, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.lTensor_tmul,
        LinearMap.flip_apply, LinearMap.mul_apply']
      rw [← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub,
        ← associator_apply, ← associator_apply, associator_cycle_left q x p]
    exact DFunLike.congr_fun hLR z

variable {N}

@[simp]
theorem tensor_octSMulRight_tmul (n : N) (x p : DivisionOctonionReal) :
    (n ⊗ₜ[ℝ] x) ◃ p = n ⊗ₜ[ℝ] (x * p) := by
  change tensorOctRight N (n ⊗ₜ[ℝ] x) p = n ⊗ₜ[ℝ] (x * p)
  simp [tensorOctRight]

@[simp]
theorem tensor_octSMulLeft_tmul (p : DivisionOctonionReal) (n : N) (x : DivisionOctonionReal) :
    p ▹ (n ⊗ₜ[ℝ] x) = n ⊗ₜ[ℝ] (p * x) := by
  change tensorOctLeft N p (n ⊗ₜ[ℝ] x) = n ⊗ₜ[ℝ] (p * x)
  simp [tensorOctLeft]

end TensorBimodule

section TensorIso

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [OctBimodule M]

/-- Corestriction of `reProj` onto `reSubmodule M`. -/
noncomputable def reProjSub : M →ₗ[ℝ] reSubmodule M :=
  (reProj (M := M)).codRestrict (reSubmodule M) reProj_mem

@[simp]
theorem coe_reProjSub (m : M) : (reProjSub m : M) = reProj m := by rfl

/-- Proposition 2.3(2) (`251103Oselfadjoint.tex:341`, `\label{prop:real_part}`):
canonical `ℝ`-linear isomorphism `Re M ⊗_ℝ 𝕆 ≃ₗ[ℝ] M` intertwining both left and right
`𝕆`-actions. -/
noncomputable def octBimoduleTensorEquiv :
    (reSubmodule M ⊗[ℝ] DivisionOctonionReal) ≃ₗ[ℝ] M :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (RightOctModule.octSMulRight.comp (reSubmodule M).subtype))
    { toFun m := ∑ j : Fin 8, reProjSub (m ◃ star (octBasis j)) ⊗ₜ[ℝ] octBasis j
      map_add' x y := by
        simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' r x := by
        simp only [map_smul, LinearMap.smul_apply, TensorProduct.smul_tmul', RingHom.id_apply,
          Finset.smul_sum] }
    (by
      ext m
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        map_sum, TensorProduct.lift.tmul, Submodule.coe_subtype, coe_reProjSub]
      exact (eq_sum_reProj_octBasis m).symm)
    (TensorProduct.ext' fun u p ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul,
        Submodule.coe_subtype, LinearMap.id_apply]
      have hterm : ∀ j : Fin 8,
          reProjSub (((u : M) ◃ p) ◃ star (octBasis j)) =
            octRe (p * star (octBasis j)) • u := by
        intro j
        ext
        rw [coe_reProjSub,
          sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 p (star (octBasis j))),
          reProj_octSMulRight_of_mem u.2, Submodule.coe_smul]
      simp only [hterm, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
      rw [← oct_eq_sum_octBasis p])

@[simp]
theorem octBimoduleTensorEquiv_tmul (u : reSubmodule M) (p : DivisionOctonionReal) :
    octBimoduleTensorEquiv (u ⊗ₜ[ℝ] p) = (u : M) ◃ p := by rfl

theorem octBimoduleTensorEquiv_symm_apply (m : M) :
    octBimoduleTensorEquiv.symm m =
      ∑ j : Fin 8, reProjSub (m ◃ star (octBasis j)) ⊗ₜ[ℝ] octBasis j := by rfl

/-- `octBimoduleTensorEquiv` intertwines the right `𝕆`-action (`Proposition 2.3(2)`). -/
theorem octBimoduleTensorEquiv_map_octSMulRight
    (z : reSubmodule M ⊗[ℝ] DivisionOctonionReal) (q : DivisionOctonionReal) :
    octBimoduleTensorEquiv (z ◃ q) = octBimoduleTensorEquiv z ◃ q := by
  let L := octBimoduleTensorEquiv.toLinearMap.comp
    ((RightOctModule.octSMulRight (M := reSubmodule M ⊗[ℝ] DivisionOctonionReal)).flip q)
  let R := ((RightOctModule.octSMulRight (M := M)).flip q).comp octBimoduleTensorEquiv.toLinearMap
  have hLR : L = R := TensorProduct.ext' fun u p ↦ by
    simp only [L, R, LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_coe,
      tensor_octSMulRight_tmul, octBimoduleTensorEquiv_tmul]
    exact (sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 p q)).symm
  exact DFunLike.congr_fun hLR z

/-- `octBimoduleTensorEquiv` intertwines the left `𝕆`-action (`Proposition 2.3(2)`). -/
theorem octBimoduleTensorEquiv_map_octSMulLeft
    (q : DivisionOctonionReal) (z : reSubmodule M ⊗[ℝ] DivisionOctonionReal) :
    octBimoduleTensorEquiv (q ▹ z) = q ▹ octBimoduleTensorEquiv z := by
  let L := octBimoduleTensorEquiv.toLinearMap.comp
    (LeftOctModule.octSMulLeft (M := reSubmodule M ⊗[ℝ] DivisionOctonionReal) q)
  let R := (LeftOctModule.octSMulLeft (M := M) q).comp octBimoduleTensorEquiv.toLinearMap
  have hLR : L = R := TensorProduct.ext' fun u p ↦ by
    simp only [L, R, LinearMap.comp_apply, LinearEquiv.coe_coe, tensor_octSMulLeft_tmul,
      octBimoduleTensorEquiv_tmul]
    rw [← sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2 q p),
      ← mem_reSubmodule_iff_comm.mp u.2 q,
      sub_eq_zero.mp (midAssoc_eq_zero_of_mem_reSubmodule u.2 q p)]
  exact DFunLike.congr_fun hLR z

end TensorIso

end Papers.arxiv_2512_04707
