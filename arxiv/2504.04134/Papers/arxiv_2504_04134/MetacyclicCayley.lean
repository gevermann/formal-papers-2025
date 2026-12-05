module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Chen, Xuanrui Hu, "Spectra and
   eigenspaces of non-normal Cayley graphs", arXiv:2504.04134 (v1),
   https://arxiv.org/abs/2504.04134, DOI: https://doi.org/10.1016/j.disc.2025.114666. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.GroupTheory.Holomorph.Basic
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Papers.arxiv_2504_04134.SplitExtensionSpectrum

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Spectra and Eigenspaces of Non-Normal Split Metacyclic Cayley Graphs

Formalizes Corollary 3.3 (`\label{col33}`, `lines 179–187`, deduced from Theorem 3.1 in
`SplitExtensionSpectrum`) and Remark 3.4 (`\label{rem34}`, `lines 189–191`) of Yang Chen and
Xuanrui Hu (`arXiv:2504.04134v1`), for internal split metacyclic groups $G = C_m \rtimes C_l$,
`SplitMetacyclicGroup m l u₀ hu₀`, and a 20-vertex witness on `SplitMetacyclicGroup 5 4`.

## Main declarations

- **Cyclic power enumerations and 1D unitary irreps**: `cyclicPowEquiv`, `cyclicIrrep`,
  `cyclicFourierVec`, `irrepMatrixCol_cyclicIrrep_pow`.
- **Internal split metacyclic Cayley spectra and eigenspaces (`\label{col33}`)**:
  `metacyclicConnSet`, `metacyclicConnSet_indicator_isSplitExtWeight`, `metacyclicEigenvalue`,
  `metacyclicProdEquiv`, `metacyclicEigenvector`, `basisMetacyclicEigenvector`,
  `mulVec_adjMatrix_cayley_metacyclicEigenvector`, `charpoly_adjMatrix_cayley_metacyclicConnSet`,
  `spectrum_adjMatrix_cayley_metacyclicConnSet`, `eigenspace_adjMatrix_cayley_metacyclicConnSet`,
  `spectrum_adjMatrix_rightCayley_metacyclicConnSet`,
  `eigenspace_adjMatrix_rightCayley_metacyclicConnSet`,
  `spectrum_adjMatrix_mulCayley_metacyclicConnSet`.
- **Canonical `SplitMetacyclicGroup` specialization**: `splitMetacyclicActingSubgroup`,
  `isComplement_splitMetacyclic`, `splitMetacyclicBaseGen`, `splitMetacyclicActingGen`,
  `splitMetacyclicGroup_cayley_spectrum`, `splitMetacyclicGroup_cayley_eigenspace`,
  `splitMetacyclicGroup_rightCayley_spectrum_and_eigenspace`.
- **Remark 3.4 and $F_{20}$ witness (`\label{rem34}`)**: `rem34ConnSet`, `rem34Slices`,
  `rem34_three_le_m_and_two_le_l`, `rem34_conj_pow_r_eq`, `rem34_conj_pow_r_notMem`,
  `rem34ConnSet_indicator_not_mem_classFunction`, `rem34_rightCayley_spectrum_and_eigenspace`,
  `splitMetacyclic_five_four_rem34_witness`.

## Source correspondence

- `main.tex` (`arXiv:2504.04134v1`):
  - Corollary 3.3 (`\label{col33}`, `lines 179–187`): `metacyclicConnSet`,
    `metacyclicEigenvalue`, `metacyclicEigenvector`, `spectrum_adjMatrix_cayley_metacyclicConnSet`,
    `eigenspace_adjMatrix_cayley_metacyclicConnSet`, `splitMetacyclicGroup_cayley_spectrum`,
    `splitMetacyclicGroup_cayley_eigenspace`.
  - Remark 3.4 (`\label{rem34}`, `lines 189–191`): `rem34ConnSet`, `rem34_conj_pow_r_eq`,
    `rem34_conj_pow_r_notMem`, `rem34ConnSet_indicator_not_mem_classFunction`,
    `rem34_rightCayley_spectrum_and_eigenspace`, `splitMetacyclic_five_four_rem34_witness`.
-/

public section
namespace Papers.arxiv_2504_04134
open scoped BigOperators InnerProductSpace Kronecker Matrix Pointwise

/-! ### 1. Cyclic Power Enumerations and 1-Dimensional Unitary Irreducible Representations -/
section CyclicIrreps
variable {C : Type*} [Group C]

private lemma mul_comm_of_zpowers_eq_top {c₀ : C} (hc₀_gen : Subgroup.zpowers c₀ = ⊤) (x y : C) :
    x * y = y * x := by
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hc₀_gen.symm ▸ Subgroup.mem_top x)
  obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hc₀_gen.symm ▸ Subgroup.mem_top y)
  rw [← zpow_add, ← zpow_add, add_comm]

private noncomputable def cyclicConjClassesEquiv {c₀ : C} (hc₀_gen : Subgroup.zpowers c₀ = ⊤) :
    C ≃ ConjClasses C :=
  Equiv.ofBijective ConjClasses.mk ⟨fun x y hxy ↦ by
    obtain ⟨z, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy)
    rw [mul_comm_of_zpowers_eq_top hc₀_gen z x, mul_inv_cancel_right], ConjClasses.mk_surjective⟩

private lemma cexp_two_pi_mul_I_nat (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  rw [mul_comm _ (k : ℂ), Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

section CyclicGen
variable {n : ℕ} [NeZero n] {c₀ : C} (hc₀_ord : orderOf c₀ = n)
  (hc₀_gen : Subgroup.zpowers c₀ = ⊤)
include hc₀_ord hc₀_gen

private lemma pow_fin_bijective : Function.Bijective (fun t : Fin n ↦ c₀ ^ t.1) := by
  refine ⟨fun t₁ t₂ h ↦ Fin.ext (pow_injOn_Iio_orderOf (hc₀_ord ▸ t₁.2) (hc₀_ord ▸ t₂.2) h),
    fun x ↦ ?_⟩
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hc₀_gen.symm ▸ Subgroup.mem_top x)
  have hpos : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine ⟨⟨(z % n).toNat, by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne')]
    exact Int.emod_lt_of_pos z hpos⟩, ?_⟩
  dsimp only
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne'), ← hc₀_ord,
    zpow_mod_orderOf, hz]

/-- Canonical power enumeration `Fin n ≃ C` sending `t` to `c₀ ^ t.1` for `⟨c₀⟩ = C`. -/
noncomputable def cyclicPowEquiv : Fin n ≃ C :=
  Equiv.ofBijective (fun t : Fin n ↦ c₀ ^ t.1) (pow_fin_bijective hc₀_ord hc₀_gen)
@[simp, grind =] theorem cyclicPowEquiv_apply (t : Fin n) :
    cyclicPowEquiv hc₀_ord hc₀_gen t = c₀ ^ t.1 := (rfl)
@[simp] theorem cyclicPowEquiv_symm_pow (t : Fin n) :
    (cyclicPowEquiv hc₀_ord hc₀_gen).symm (c₀ ^ t.1) = t :=
  (cyclicPowEquiv hc₀_ord hc₀_gen).symm_apply_apply t
@[simp] theorem cyclicPowEquiv_symm_one : ((cyclicPowEquiv hc₀_ord hc₀_gen).symm 1).1 = 0 := by
  rw [show (1 : C) = c₀ ^ (⟨0, NeZero.pos n⟩ : Fin n).1 by simp, cyclicPowEquiv_symm_pow]
/-- Cardinality of a finite cyclic group generated by `c₀` of order `n`. -/
theorem card_of_cyclic_gen [Fintype C] : Fintype.card C = n := by
  rw [← Fintype.card_congr (cyclicPowEquiv hc₀_ord hc₀_gen), Fintype.card_fin]

private lemma cyclicPhase_mul (u : Fin n) (x y : C) :
    let idx := fun g : C ↦ ((cyclicPowEquiv hc₀_ord hc₀_gen).symm g).1
    Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) * ((idx (x * y) : ℕ) : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) * ((idx x : ℕ) : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) * ((idx y : ℕ) : ℂ) / (n : ℂ)) := by
  intro idx; let e := cyclicPowEquiv hc₀_ord hc₀_gen; let a := (e.symm x).1; let b := (e.symm y).1
  have hxy : idx (x * y) = (a + b) % n := by
    have ha : c₀ ^ a = x :=
      (cyclicPowEquiv_apply hc₀_ord hc₀_gen _).symm.trans (e.apply_symm_apply x)
    have hb : c₀ ^ b = y :=
      (cyclicPowEquiv_apply hc₀_ord hc₀_gen _).symm.trans (e.apply_symm_apply y)
    refine congrArg Fin.val (e.injective (show e (e.symm (x * y)) =
        e ⟨(a + b) % n, Nat.mod_lt _ (NeZero.pos n)⟩ from ?_))
    change c₀ ^ idx (x * y) = c₀ ^ ((a + b) % n)
    rw [← cyclicPowEquiv_apply hc₀_ord hc₀_gen, e.apply_symm_apply, ← ha, ← hb, ← pow_add,
      ← hc₀_ord, pow_mod_orderOf]
  have hdiv : ((a : ℂ) + b) = n * (((a + b) / n : ℕ) : ℂ) + ((idx (x * y) : ℕ) : ℂ) := by
    rw [hxy]; exact_mod_cast (Nat.div_add_mod _ n).symm
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← Complex.exp_add]
  have heq : 2 * Real.pi * Complex.I * (u.1 : ℂ) * (a : ℂ) / n + 2 * Real.pi * Complex.I *
      (u.1 : ℂ) * (b : ℂ) / n = 2 * Real.pi * Complex.I * ((u.1 * ((a + b) / n) : ℕ) : ℂ) +
        2 * Real.pi * Complex.I * (u.1 : ℂ) * (idx (x * y) : ℂ) / n := by
    rw [Nat.cast_mul]; calc
      _ = 2 * Real.pi * Complex.I * (u.1 : ℂ) * ((a : ℂ) + b) / n := by ring
      _ = 2 * Real.pi * Complex.I * (u.1 : ℂ) * (n * (((a + b) / n : ℕ) : ℂ) +
          (idx (x * y) : ℂ)) / n := by rw [hdiv]
      _ = _ := by field_simp [hn0]
  rw [heq, Complex.exp_add, cexp_two_pi_mul_I_nat, one_mul]

/-- The `u`-th 1D complex unitary irrep of `C = ⟨c₀⟩` sending `c₀ ^ t ↦ exp (2πi u t / n)`. -/
noncomputable def cyclicIrrep (u : Fin n) : Representation ℂ C (EuclideanSpace ℂ (Fin 1)) where
  toFun g := Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) *
    ((((cyclicPowEquiv hc₀_ord hc₀_gen).symm g).1 : ℕ) : ℂ) / (n : ℂ)) • LinearMap.id
  map_one' := by ext v i; simp [cyclicPowEquiv_symm_one]
  map_mul' x y := by
    ext v i; change Complex.exp _ * (v.ofLp i) = Complex.exp _ * (Complex.exp _ * (v.ofLp i))
    rw [cyclicPhase_mul hc₀_ord hc₀_gen u x y, mul_assoc]
/-- Definitional formula for `cyclicIrrep`. -/
theorem cyclicIrrep_def (u : Fin n) (g : C) : cyclicIrrep hc₀_ord hc₀_gen u g =
    Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) * ((((cyclicPowEquiv hc₀_ord hc₀_gen).symm
      g).1 : ℕ) : ℂ) / (n : ℂ)) • LinearMap.id := (rfl)
@[simp] theorem cyclicIrrep_pow (u t : Fin n) : cyclicIrrep hc₀_ord hc₀_gen u (c₀ ^ t.1) =
    Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) * (t.1 : ℂ) / (n : ℂ)) • LinearMap.id := by
  rw [cyclicIrrep_def, cyclicPowEquiv_symm_pow]
/-- Every 1-dimensional cyclic representation `cyclicIrrep` is irreducible. -/
instance cyclicIrrep_isIrreducible (u : Fin n) : (cyclicIrrep hc₀_ord hc₀_gen u).IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one _ finrank_euclideanSpace_fin
/-- Every 1-dimensional cyclic representation `cyclicIrrep` is unitary. -/
theorem cyclicIrrep_unitary (u : Fin n) (g : C) (x y : EuclideanSpace ℂ (Fin 1)) :
    ⟪cyclicIrrep hc₀_ord hc₀_gen u g x, cyclicIrrep hc₀_ord hc₀_gen u g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [cyclicIrrep_def, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_smul_left, inner_smul_right, ← mul_assoc]
  set r : ℝ := 2 * Real.pi * (u.1 : ℝ) * (((cyclicPowEquiv hc₀_ord hc₀_gen).symm g).1 : ℝ) / n
  have hexp : 2 * Real.pi * Complex.I * (u.1 : ℂ) *
      ((((cyclicPowEquiv hc₀_ord hc₀_gen).symm g).1 : ℕ) : ℂ) / (n : ℂ) = (r : ℂ) * Complex.I := by
    dsimp only [r]; push_cast; ring
  have hconj : (starRingEnd ℂ) (Complex.exp ((r : ℂ) * Complex.I)) =
      Complex.exp (-((r : ℂ) * Complex.I)) := by rw [← Complex.exp_conj]; congr 1; simp
  rw [hexp, hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
/-- Character of `cyclicIrrep` evaluated at `c₀ ^ t.1`. -/
@[simp] theorem cyclicIrrep_character_pow (u t : Fin n) :
    (cyclicIrrep hc₀_ord hc₀_gen u).character (c₀ ^ t.1) =
      Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) * (t.1 : ℂ) / (n : ℂ)) := by
  simp [Representation.character, cyclicIrrep_pow]
/-- Character of `cyclicIrrep` at `1` equals `1`. -/
theorem cyclicIrrep_character_one (u : Fin n) :
    (cyclicIrrep hc₀_ord hc₀_gen u).character 1 = 1 := by
  rw [character_one_eq_finrank, finrank_euclideanSpace_fin, Nat.cast_one]
/-- Distinct frequencies `u₁ ≠ u₂` in `Fin n` yield non-isomorphic `cyclicIrrep`. -/
theorem cyclicIrrep_pairwise_isEmpty_equiv : Pairwise fun u₁ u₂ ↦ IsEmpty
    ((cyclicIrrep hc₀_ord hc₀_gen u₁).Equiv (cyclicIrrep hc₀_ord hc₀_gen u₂)) := by
  have hle {a b : ℕ} (hab : a ≤ b) (hbn : b < n) (heq : Complex.exp (2 * Real.pi * Complex.I *
      (a : ℂ) / n) = Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / n)) : a = b := by
    have hadd : ((b - a : ℕ) : ℂ) + a = b := by exact_mod_cast Nat.sub_add_cancel hab
    have hdiv : Complex.exp (2 * Real.pi * Complex.I * ((b - a : ℕ) : ℂ) / (n : ℂ)) = 1 :=
      mul_right_cancel₀ (Complex.exp_ne_zero _) (by
        rw [← Complex.exp_add, one_mul, show 2 * Real.pi * Complex.I * ((b - a : ℕ) : ℂ) / n +
          2 * Real.pi * Complex.I * (a : ℂ) / n = 2 * Real.pi * Complex.I * (b : ℂ) / n by
          rw [← hadd]; ring, heq])
    have hz := Nat.eq_zero_of_dvd_of_lt
      ((Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne n)).mp hdiv) (by omega)
    omega
  intro u₁ u₂ hne; refine ⟨fun e ↦ hne ?_⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · exact Subsingleton.elim u₁ u₂
  · have hc := congrFun (Representation.char_iso e)
      (c₀ ^ (⟨1, Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne n, hn1⟩⟩ : Fin n).1)
    rw [cyclicIrrep_character_pow, cyclicIrrep_character_pow] at hc
    simp only [Nat.cast_one, mul_one] at hc; ext
    rcases le_total u₁.1 u₂.1 with h12 | h21
    exacts [hle h12 u₂.2 hc, (hle h21 u₁.2 hc.symm).symm]
/-- For a cyclic group `C` of order `n`, `Nat.card (Fin n) = Nat.card (ConjClasses C)`. -/
theorem natCard_fin_eq_natCard_conjClasses : Nat.card (Fin n) = Nat.card (ConjClasses C) :=
  Nat.card_congr ((cyclicPowEquiv hc₀_ord hc₀_gen).trans (cyclicConjClassesEquiv hc₀_gen))
end CyclicGen

/-- Normalized discrete Fourier vector $\frac{1}{\sqrt{n}}(1, \ldots, e^{2\pi i u (n-1) / n})^T$. -/
noncomputable def cyclicFourierVec (n : ℕ) (u : Fin n) : Fin n → ℂ := fun t ↦
  ((1 / Real.sqrt n : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) * (t.1 : ℂ) / n)
/-- Definitional formula for `cyclicFourierVec`. -/
theorem cyclicFourierVec_def (n : ℕ) (u : Fin n) : cyclicFourierVec n u = fun t ↦ ((1 / Real.sqrt
    n : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) * (t.1 : ℂ) / (n : ℂ)) := (rfl)
@[simp, grind =] theorem cyclicFourierVec_apply (n : ℕ) (u t : Fin n) : cyclicFourierVec n u t =
    ((1 / Real.sqrt n : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) * (t.1 : ℂ) /
    (n : ℂ)) := (rfl)
/-- Evaluating `irrepMatrixCol` of `cyclicIrrep` on `c₀ ^ t.1` gives `cyclicFourierVec n u t`. -/
theorem irrepMatrixCol_cyclicIrrep_pow [Fintype C] {n : ℕ} [NeZero n] {c₀ : C} (hc₀_ord : orderOf
    c₀ = n) (hc₀_gen : Subgroup.zpowers c₀ = ⊤) (u : Fin n) (i j : Fin 1) (t : Fin n) :
    irrepMatrixCol (cyclicIrrep hc₀_ord hc₀_gen) (fun _ ↦ EuclideanSpace.basisFun (Fin 1) ℂ) u i j
    (c₀ ^ t.1) = cyclicFourierVec n u t := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, irrepMatrixCol_apply, cyclicIrrep_pow,
    finrank_euclideanSpace_fin, card_of_cyclic_gen hc₀_ord hc₀_gen, Nat.cast_one, Real.sqrt_one,
    map_smul, LinearMap.toMatrix_id, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    cyclicFourierVec_apply]
end CyclicIrreps

/-! ### 2. Corollary 3.3 for Internal Split Metacyclic Groups (`\label{col33}`, `lines 179–187`) -/
section InternalMetacyclic
variable {G : Type*} [Group G]

/-- Connection set $S = S_0 \cup h_0 S_1 \cup \cdots \cup h_0^{l-1} S_{l-1}$ (`line 182`). -/
def metacyclicConnSet {K H : Subgroup G} {l : ℕ} (h₀ : H) (S_slice : Fin l → Set K) : Set G :=
  ⋃ t : Fin l, (fun x : K ↦ ((h₀ : G) ^ t.1) * (x : G)) '' S_slice t
/-- Definitional formula for `metacyclicConnSet`. -/
theorem metacyclicConnSet_def {K H : Subgroup G} {l : ℕ} (h₀ : H) (S_slice : Fin l → Set K) :
    metacyclicConnSet h₀ S_slice = ⋃ t : Fin l, (fun x : K ↦ ((h₀ : G) ^ t.1) * (x : G)) ''
    S_slice t := (rfl)
@[simp, grind =] theorem mem_metacyclicConnSet_iff {K H : Subgroup G} {l : ℕ} (h₀ : H) (S_slice :
    Fin l → Set K) (g : G) : g ∈ metacyclicConnSet h₀ S_slice ↔ ∃ (t : Fin l) (x : K), x ∈
    S_slice t ∧ ((h₀ : G) ^ t.1) * (x : G) = g := by simp [metacyclicConnSet_def]
/-- Slice membership `(h₀ ^ t) * x ∈ metacyclicConnSet h₀ S_slice ↔ x ∈ S_slice t`. -/
theorem mem_metacyclicConnSet_mul_iff {K H : Subgroup G} {l : ℕ} [NeZero l]
    (hHK : Subgroup.IsComplement (H : Set G) (K : Set G)) {h₀ : H} (hh₀_ord : orderOf h₀ = l)
    (hh₀_gen : Subgroup.zpowers h₀ = ⊤) (S_slice : Fin l → Set K) (t : Fin l) (x : K) :
    ((h₀ : G) ^ t.1) * (x : G) ∈ metacyclicConnSet h₀ S_slice ↔ x ∈ S_slice t := by
  rw [mem_metacyclicConnSet_iff]; refine ⟨fun ⟨t', x', hx', heq⟩ ↦ ?_, fun hx ↦ ⟨t, x, hx, rfl⟩⟩
  have hp := congrArg (complementProdEquiv hHK) (show ((h₀ ^ t'.1 : H) : G) * x' =
    ((h₀ ^ t.1 : H) : G) * x by simpa only [SubmonoidClass.coe_pow] using heq)
  rw [complementProdEquiv_mul, complementProdEquiv_mul, Prod.mk.injEq] at hp
  have ht : t' = t := (cyclicPowEquiv hh₀_ord hh₀_gen).injective hp.1
  subst ht; exact hp.2 ▸ hx'

private lemma conj_zpow_mem_slice_iff {K H : Subgroup G} [hKN : K.Normal] {l : ℕ} [NeZero l]
    {h₀ : H} (hh₀_ord : orderOf h₀ = l) {S_slice : Fin l → Set K} (hSlice : ∀ (t : Fin l) (x : K),
    x ∈ S_slice t → (⟨(h₀ : G) * (x : G) * (h₀ : G)⁻¹, hKN.conj_mem x.1 x.2 (h₀ : G)⟩ : K) ∈
    S_slice t) (t : Fin l) (z : ℤ) (x : K) : (⟨((h₀ : G) ^ z) * (x : G) * ((h₀ : G) ^ z)⁻¹,
    hKN.conj_mem x.1 x.2 ((h₀ : G) ^ z)⟩ : K) ∈ S_slice t ↔ x ∈ S_slice t := by
  have hpow (n : ℕ) (y : K) (hy : y ∈ S_slice t) : (⟨((h₀ : G) ^ n) * (y : G) * ((h₀ : G) ^ n)⁻¹,
      hKN.conj_mem y.1 y.2 ((h₀ : G) ^ n)⟩ : K) ∈ S_slice t := by
    induction n with
    | zero => simpa using hy
    | succ n ih => convert hSlice t _ ih using 1; ext; simp only [pow_succ']; group
  have hfwd (w : ℤ) (y : K) (hy : y ∈ S_slice t) : (⟨((h₀ : G) ^ w) * (y : G) * ((h₀ : G) ^ w)⁻¹,
      hKN.conj_mem y.1 y.2 ((h₀ : G) ^ w)⟩ : K) ∈ S_slice t := by
    have hpos : (0 : ℤ) < l := Nat.cast_pos.mpr (NeZero.pos l)
    convert hpow (w % (l : ℤ)).toNat y hy using 1; ext; dsimp only
    have ho : orderOf (h₀ : G) = l :=
      (orderOf_injective H.subtype H.subtype_injective h₀).trans hh₀_ord
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg w hpos.ne'), ← ho, zpow_mod_orderOf]
  refine ⟨fun h ↦ ?_, hfwd z x⟩; convert hfwd (-z) _ h using 1; ext; dsimp only; group

/-- **Key Bridge to Theorem 3.1**: conjugation-closed slices give `IsSplitExtWeight`. -/
theorem metacyclicConnSet_indicator_isSplitExtWeight {K H : Subgroup G} [hKN : K.Normal]
    {l : ℕ} [NeZero l] (hHK : Subgroup.IsComplement (H : Set G) (K : Set G)) {k₀ : K} (hk₀_gen :
    Subgroup.zpowers k₀ = ⊤) {h₀ : H} (hh₀_ord : orderOf h₀ = l) (hh₀_gen : Subgroup.zpowers h₀ = ⊤)
    {S_slice : Fin l → Set K} (hSlice : ∀ (t : Fin l) (x : K), x ∈ S_slice t → (⟨(h₀ : G) * (x :
    G) * (h₀ : G)⁻¹, hKN.conj_mem x.1 x.2 (h₀ : G)⟩ : K) ∈ S_slice t) : IsSplitExtWeight K H
    ((metacyclicConnSet h₀ S_slice).indicator 1) := by
  rw [isSplitExtWeight_iff]; refine ⟨fun g k h ↦ ?_, fun k h h' ↦ ?_⟩
  · let h₁ := (complementProdEquiv hHK g).1; let k₁ := (complementProdEquiv hHK g).2
    have hg : (h₁ : G) * k₁ = g := (complementProdEquiv hHK).injective (complementProdEquiv_mul ..)
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hh₀_gen.symm ▸ Subgroup.mem_top h₁)
    have hh₁ : (h₁ : G) = (h₀ : G) ^ z := by
      simpa only [Subgroup.coe_zpow] using congrArg (Subtype.val : H → G) hz.symm
    have hkc : (k₁ : G) * k * (k₁ : G)⁻¹ = k := by
      simpa using congrArg (Subtype.val : K → G)
        (by rw [mul_comm_of_zpowers_eq_top hk₀_gen k₁ k, mul_inv_cancel_right] : k₁ * k * k₁⁻¹ = k)
    let t := (cyclicPowEquiv hh₀_ord hh₀_gen).symm h
    have hhp : (h : G) = (h₀ : G) ^ t.1 := by
      have ht : (h₀ ^ t.1 : H) = h := (cyclicPowEquiv hh₀_ord hh₀_gen).apply_symm_apply h
      simpa only [SubmonoidClass.coe_pow] using congrArg (Subtype.val : H → G) ht.symm
    let k' : K := ⟨((h₀ : G) ^ z) * k * ((h₀ : G) ^ z)⁻¹, hKN.conj_mem k.1 k.2 _⟩
    have hm_iff : (h : G) * (g * (k : G) * g⁻¹) ∈ metacyclicConnSet h₀ S_slice ↔
        (h : G) * k ∈ metacyclicConnSet h₀ S_slice := by
      rw [show g * (k : G) * g⁻¹ = (k' : G) by
          calc g * (k : G) * g⁻¹ = (h₁ : G) * ((k₁ : G) * k * (k₁ : G)⁻¹) * (h₁ : G)⁻¹ := by
                rw [← hg]; group
            _ = (k' : G) := by rw [hkc, hh₁],
        hhp, mem_metacyclicConnSet_mul_iff hHK hh₀_ord hh₀_gen S_slice t k',
        mem_metacyclicConnSet_mul_iff hHK hh₀_ord hh₀_gen S_slice t k]
      exact conj_zpow_mem_slice_iff hh₀_ord hSlice t z k
    by_cases hm : (h : G) * k ∈ metacyclicConnSet h₀ S_slice
    · simp only [Set.indicator_of_mem (hm_iff.mpr hm), Set.indicator_of_mem hm, Pi.one_apply]
    · simp only [Set.indicator_of_notMem (mt hm_iff.mp hm), Set.indicator_of_notMem hm]
  · have hhc : (h' : G) * (h : G) * (h' : G)⁻¹ = h := by
      simpa using congrArg (Subtype.val : H → G)
        (by rw [mul_comm_of_zpowers_eq_top hh₀_gen h' h, mul_inv_cancel_right] : h' * h * h'⁻¹ = h)
    rw [hhc]

/-- The `(u, v)`-eigenvalue
$\sum_{t=0}^{l-1} e^{2\pi i u t / l} \sum_{k_0^s \in S_t} e^{2\pi i v s / m}$ (`line 184`). -/
noncomputable def metacyclicEigenvalue {K : Type*} [Group K] {m l : ℕ} (S_slice : Fin l → Set K)
    (k₀ : K) (u : Fin l) (v : Fin m) : ℂ := by
  classical
  exact ∑ t : Fin l, Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) * (t.1 : ℂ) / (l : ℂ)) *
    ∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ k₀ ^ s.1 ∈ S_slice t),
      Complex.exp (2 * Real.pi * Complex.I * (v.1 : ℂ) * (s.1 : ℂ) / (m : ℂ))
/-- Explicit `Finset.filter` formula for `metacyclicEigenvalue` (`main.tex` `line 184`). -/
theorem metacyclicEigenvalue_eq {K : Type*} [Group K] {m l : ℕ} (S_slice : Fin l → Set K)
    [∀ t, DecidablePred (· ∈ S_slice t)] (k₀ : K) (u : Fin l) (v : Fin m) :
    metacyclicEigenvalue S_slice k₀ u v = ∑ t : Fin l, Complex.exp (2 * Real.pi * Complex.I * (u.1 :
    ℂ) * (t.1 : ℂ) / (l : ℂ)) * ∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ k₀ ^ s.1 ∈ S_slice t),
    Complex.exp (2 * Real.pi * Complex.I * (v.1 : ℂ) * (s.1 : ℂ) / (m : ℂ)) := by
  simp only [metacyclicEigenvalue]
  refine Finset.sum_congr rfl fun t _ ↦ congrArg _ (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext s; simp

section FiniteInternal
variable {K H : Subgroup G} {m l : ℕ} [NeZero m] [NeZero l]
  (hHK : Subgroup.IsComplement (H : Set G) (K : Set G)) {k₀ : K} (hk₀_ord : orderOf k₀ = m)
  (hk₀_gen : Subgroup.zpowers k₀ = ⊤) {h₀ : H} (hh₀_ord : orderOf h₀ = l)
  (hh₀_gen : Subgroup.zpowers h₀ = ⊤)
include hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen

/-- Coordinate equivalence `G ≃ Fin l × Fin m` sending `(h₀ ^ t) * (k₀ ^ s)` to `(t, s)`. -/
noncomputable def metacyclicProdEquiv : G ≃ Fin l × Fin m :=
  (complementProdEquiv hHK).trans
    (Equiv.prodCongr (cyclicPowEquiv hh₀_ord hh₀_gen).symm (cyclicPowEquiv hk₀_ord hk₀_gen).symm)
@[simp] theorem metacyclicProdEquiv_mul_pow (t : Fin l) (s : Fin m) :
    metacyclicProdEquiv hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen (((h₀ : G) ^ t.1) * ((k₀ : G) ^ s.1))
      = (t, s) := by
  rw [show ((h₀ : G) ^ t.1) * ((k₀ : G) ^ s.1) = ((h₀ ^ t.1 : H) : G) * ((k₀ ^ s.1 : K) : G) by
    simp]
  simp only [metacyclicProdEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    complementProdEquiv_mul, Prod.map_apply, cyclicPowEquiv_symm_pow]
/-- Normalized Kronecker eigenvector on `G` associated with `(u, v) : Fin l × Fin m` (`line 186`).
-/
noncomputable def metacyclicEigenvector (u : Fin l) (v : Fin m) : G → ℂ := fun g ↦
  let ts := metacyclicProdEquiv hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen g
  cyclicFourierVec l u ts.1 * cyclicFourierVec m v ts.2
/-- Definitional formula for `metacyclicEigenvector`. -/
theorem metacyclicEigenvector_def (u : Fin l) (v : Fin m) :
    metacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen u v = fun g ↦
      let ts := metacyclicProdEquiv hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen g
      cyclicFourierVec l u ts.1 * cyclicFourierVec m v ts.2 := (rfl)
/-- Explicit value of `metacyclicEigenvector` on `(h₀ : G) ^ t.1 * (k₀ : G) ^ s.1` (`line 186`). -/
@[simp] theorem metacyclicEigenvector_mul_pow (u t : Fin l) (v s : Fin m) :
    metacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen u v (((h₀ : G) ^ t.1) * ((k₀ : G) ^
      s.1)) = ((1 / Real.sqrt l : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) *
      (t.1 : ℂ) / (l : ℂ)) * (((1 / Real.sqrt m : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
      (v.1 : ℂ) * (s.1 : ℂ) / (m : ℂ))) := by
  rw [metacyclicEigenvector_def]; simp
/-- Kronecker-product column identity for `metacyclicEigenvector` (`main.tex` `line 186`). -/
theorem metacyclicEigenvector_kronecker (u : Fin l) (v : Fin m) (t : Fin l) (s : Fin m) :
    ((Matrix.of fun i (_ : Unit) ↦ cyclicFourierVec l u i) ⊗ₖ (Matrix.of fun j (_ : Unit) ↦
    cyclicFourierVec m v j)) (t, s) ((), ()) = metacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord
    hh₀_gen u v (((h₀ : G) ^ t.1) * ((k₀ : G) ^ s.1)) := by
  rw [metacyclicEigenvector_def]; simp
/-- Theorem 3.1's `splitExtEigenvalue` specializes to `metacyclicEigenvalue`. -/
theorem splitExtEigenvalue_eq_metacyclicEigenvalue [hKN : K.Normal] [Fintype K] [Fintype
    (ConjClasses H)] {hrep : ConjClasses H → H} (hhrep : ∀ c : ConjClasses H, ConjClasses.mk (hrep
    c) = c) {S_slice : Fin l → Set K} (hSlice : ∀ (t : Fin l) (x : K), x ∈ S_slice t → (⟨(h₀ : G)
    * (x : G) * (h₀ : G)⁻¹, hKN.conj_mem x.1 x.2 (h₀ : G)⟩ : K) ∈ S_slice t) (u : Fin l) (v : Fin
    m) : splitExtEigenvalue K H (cyclicIrrep hh₀_ord hh₀_gen) (cyclicIrrep hk₀_ord hk₀_gen) hrep
    ((metacyclicConnSet h₀ S_slice).indicator 1) u v = metacyclicEigenvalue S_slice k₀ u v := by
  classical
  have : Fintype H := Fintype.ofEquiv _ (cyclicPowEquiv hh₀_ord hh₀_gen)
  rw [splitExtEigenvalue_eq_sum _ _ hhrep (metacyclicConnSet_indicator_isSplitExtWeight hHK hk₀_gen
      hh₀_ord hh₀_gen hSlice), cyclicIrrep_character_one, cyclicIrrep_character_one, mul_one,
    inv_one, one_mul, ← (cyclicPowEquiv hh₀_ord hh₀_gen).sum_comp, metacyclicEigenvalue_eq]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [cyclicPowEquiv_apply, cyclicIrrep_character_pow]; congr 1
  rw [← (cyclicPowEquiv hk₀_ord hk₀_gen).sum_comp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [cyclicPowEquiv_apply, cyclicIrrep_character_pow,
    show ((h₀ ^ t.1 : H) : G) * ((k₀ ^ s.1 : K) : G) = ((h₀ : G) ^ t.1) * ((k₀ ^ s.1 : K) : G)
      from congrArg₂ (· * ·) (SubmonoidClass.coe_pow h₀ t.1) (SubmonoidClass.coe_pow k₀ s.1),
    Set.indicator_apply, Pi.one_apply, mem_metacyclicConnSet_mul_iff hHK hh₀_ord hh₀_gen]
  by_cases hs : k₀ ^ s.1 ∈ S_slice t <;> simp [hs]
/-- Theorem 3.1's `splitExtEigenvector` specializes to `metacyclicEigenvector`. -/
theorem splitExtEigenvector_eq_metacyclicEigenvector [Fintype H] [Fintype K] (u : Fin l)
    (i j : Fin 1) (v : Fin m) (i' j' : Fin 1) :
    splitExtEigenvector (cyclicIrrep hh₀_ord hh₀_gen) (cyclicIrrep hk₀_ord hk₀_gen) (fun _ ↦
    EuclideanSpace.basisFun (Fin 1) ℂ) (fun _ ↦ EuclideanSpace.basisFun (Fin 1) ℂ) hHK u i j v i' j'
    = metacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen u v := by
  ext g; let ts := metacyclicProdEquiv hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen g
  have hg : ((h₀ : G) ^ ts.1.1) * ((k₀ : G) ^ ts.2.1) = g :=
    (metacyclicProdEquiv hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen).injective
      (metacyclicProdEquiv_mul_pow ..)
  rw [← hg, show ((h₀ : G) ^ ts.1.1) * ((k₀ : G) ^ ts.2.1) = ((h₀ ^ ts.1.1 : H) : G) * ((k₀ ^
    ts.2.1 : K) : G) by simp, splitExtEigenvector_mul, irrepMatrixCol_cyclicIrrep_pow,
    irrepMatrixCol_cyclicIrrep_pow]; simp
/-- Every `metacyclicEigenvector` is nonzero. -/
theorem metacyclicEigenvector_ne_zero (u : Fin l) (v : Fin m) :
    metacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen u v ≠ 0 := by
  classical
  have : Fintype H := Fintype.ofEquiv _ (cyclicPowEquiv hh₀_ord hh₀_gen)
  have : Fintype K := Fintype.ofEquiv _ (cyclicPowEquiv hk₀_ord hk₀_gen)
  rw [← splitExtEigenvector_eq_metacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen u 0 0 v 0
    0]
  exact splitExtEigenvector_ne_zero _ _ (cyclicIrrep_pairwise_isEmpty_equiv hh₀_ord hh₀_gen)
    (natCard_fin_eq_natCard_conjClasses hh₀_ord hh₀_gen) (cyclicIrrep_unitary hh₀_ord hh₀_gen)
    (cyclicIrrep_pairwise_isEmpty_equiv hk₀_ord hk₀_gen)
    (natCard_fin_eq_natCard_conjClasses hk₀_ord hk₀_gen) (cyclicIrrep_unitary hk₀_ord hk₀_gen)
    _ _ hHK u 0 0 v 0 0
/-- Complete `ℂ`-basis of `G → ℂ` formed by `metacyclicEigenvector`. -/
noncomputable def basisMetacyclicEigenvector : Module.Basis (Fin l × Fin m) ℂ (G → ℂ) := by
  classical
  have : Fintype H := Fintype.ofEquiv _ (cyclicPowEquiv hh₀_ord hh₀_gen)
  have : Fintype K := Fintype.ofEquiv _ (cyclicPowEquiv hk₀_ord hk₀_gen)
  let e1 : (Σ p : (Σ _u : Fin l, Fin 1), Fin 1) ≃ Fin l :=
    ⟨fun q ↦ q.1.1, fun u ↦ ⟨⟨u, 0⟩, 0⟩, fun ⟨⟨_, i⟩, j⟩ ↦ by fin_cases i; fin_cases j; rfl,
      fun _ ↦ rfl⟩
  let e2 : (Σ p : (Σ _v : Fin m, Fin 1), Fin 1) ≃ Fin m :=
    ⟨fun q ↦ q.1.1, fun v ↦ ⟨⟨v, 0⟩, 0⟩, fun ⟨⟨_, i⟩, j⟩ ↦ by fin_cases i; fin_cases j; rfl,
      fun _ ↦ rfl⟩
  exact (basisSplitExtEigenvector (cyclicIrrep hh₀_ord hh₀_gen) (cyclicIrrep hk₀_ord hk₀_gen)
    (cyclicIrrep_pairwise_isEmpty_equiv hh₀_ord hh₀_gen)
    (natCard_fin_eq_natCard_conjClasses hh₀_ord hh₀_gen) (cyclicIrrep_unitary hh₀_ord hh₀_gen)
    (cyclicIrrep_pairwise_isEmpty_equiv hk₀_ord hk₀_gen)
    (natCard_fin_eq_natCard_conjClasses hk₀_ord hk₀_gen) (cyclicIrrep_unitary hk₀_ord hk₀_gen)
    (fun _ ↦ EuclideanSpace.basisFun (Fin 1) ℂ) (fun _ ↦ EuclideanSpace.basisFun (Fin 1) ℂ)
    hHK).reindex (Equiv.prodCongr e1 e2)
@[simp] theorem basisMetacyclicEigenvector_apply (uv : Fin l × Fin m) :
    basisMetacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen uv =
      metacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen uv.1 uv.2 := by
  classical
  have : Fintype H := Fintype.ofEquiv _ (cyclicPowEquiv hh₀_ord hh₀_gen)
  have : Fintype K := Fintype.ofEquiv _ (cyclicPowEquiv hk₀_ord hk₀_gen)
  simp [basisMetacyclicEigenvector, splitExtEigenvector_eq_metacyclicEigenvector]

variable [Fintype G] [hKN : K.Normal]
/-- **Corollary 3.3 — Eigenvector equation (`\label{col33}`, `lines 180–186`)**: deduced directly
from Theorem 3.1 (`mulVec_adjMatrix_cayley_splitExtEigenvector`). -/
theorem mulVec_adjMatrix_cayley_metacyclicEigenvector {S_slice : Fin l → Set K} (hSlice : ∀ (t :
    Fin l) (x : K), x ∈ S_slice t → (⟨(h₀ : G) * (x : G) * (h₀ : G)⁻¹, hKN.conj_mem x.1 x.2 (h₀ :
    G)⟩ : K) ∈ S_slice t) (u : Fin l) (v : Fin m) : (ColorGraph.cayley G ((metacyclicConnSet h₀
    S_slice).indicator 1)).adjMatrix *ᵥ metacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen u
    v = metacyclicEigenvalue S_slice k₀ u v • metacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord
    hh₀_gen u v := by
  classical
  let hrep := (cyclicConjClassesEquiv hh₀_gen).symm
  have hhrep : ∀ c, ConjClasses.mk (hrep c) = c := (cyclicConjClassesEquiv hh₀_gen).apply_symm_apply
  rw [← splitExtEigenvector_eq_metacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen u 0 0 v 0
    0, ← splitExtEigenvalue_eq_metacyclicEigenvalue hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen hhrep
    hSlice u v]
  exact mulVec_adjMatrix_cayley_splitExtEigenvector _ _
    (cyclicIrrep_pairwise_isEmpty_equiv hh₀_ord hh₀_gen)
    (natCard_fin_eq_natCard_conjClasses hh₀_ord hh₀_gen) (cyclicIrrep_unitary hh₀_ord hh₀_gen)
    (cyclicIrrep_pairwise_isEmpty_equiv hk₀_ord hk₀_gen)
    (natCard_fin_eq_natCard_conjClasses hk₀_ord hk₀_gen) (cyclicIrrep_unitary hk₀_ord hk₀_gen)
    _ _ hHK hhrep (metacyclicConnSet_indicator_isSplitExtWeight hHK hk₀_gen hh₀_ord hh₀_gen hSlice)
    u 0 0 v 0 0
/-- **Corollary 3.3 — Characteristic polynomial (`\label{col33}`)**: deduced directly from
Theorem 3.1 (`charpoly_adjMatrix_cayley_of_isSplitExtWeight`). -/
theorem charpoly_adjMatrix_cayley_metacyclicConnSet [DecidableEq G] {S_slice : Fin l → Set K}
    (hSlice : ∀ (t : Fin l) (x : K), x ∈ S_slice t → (⟨(h₀ : G) * (x : G) * (h₀ : G)⁻¹,
    hKN.conj_mem x.1 x.2 (h₀ : G)⟩ : K) ∈ S_slice t) : (ColorGraph.cayley G ((metacyclicConnSet h₀
    S_slice).indicator 1)).adjMatrix.charpoly = ∏ u : Fin l, ∏ v : Fin m, (Polynomial.X -
    Polynomial.C (metacyclicEigenvalue S_slice k₀ u v)) := by
  classical
  let hrep := (cyclicConjClassesEquiv hh₀_gen).symm
  have hhrep : ∀ c, ConjClasses.mk (hrep c) = c := (cyclicConjClassesEquiv hh₀_gen).apply_symm_apply
  rw [charpoly_adjMatrix_cayley_of_isSplitExtWeight (cyclicIrrep hh₀_ord hh₀_gen)
    (cyclicIrrep hk₀_ord hk₀_gen) (cyclicIrrep_pairwise_isEmpty_equiv hh₀_ord hh₀_gen)
    (natCard_fin_eq_natCard_conjClasses hh₀_ord hh₀_gen) (cyclicIrrep_unitary hh₀_ord hh₀_gen)
    (cyclicIrrep_pairwise_isEmpty_equiv hk₀_ord hk₀_gen)
    (natCard_fin_eq_natCard_conjClasses hk₀_ord hk₀_gen) (cyclicIrrep_unitary hk₀_ord hk₀_gen) hHK
    hhrep (metacyclicConnSet_indicator_isSplitExtWeight hHK hk₀_gen hh₀_ord hh₀_gen hSlice)]
  refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  rw [splitExtEigenvalue_eq_metacyclicEigenvalue hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen hhrep hSlice u
    v, finrank_euclideanSpace_fin, mul_one, one_pow, pow_one]
/-- **Corollary 3.3 — Spectrum (`\label{col33}`, `lines 180–184`)**: deduced directly from
Theorem 3.1 (`spectrum_adjMatrix_cayley_of_isSplitExtWeight`). -/
theorem spectrum_adjMatrix_cayley_metacyclicConnSet [DecidableEq G] {S_slice : Fin l → Set K}
    (hSlice : ∀ (t : Fin l) (x : K), x ∈ S_slice t → (⟨(h₀ : G) * (x : G) * (h₀ : G)⁻¹,
    hKN.conj_mem x.1 x.2 (h₀ : G)⟩ : K) ∈ S_slice t) : spectrum ℂ (ColorGraph.cayley G
    ((metacyclicConnSet h₀ S_slice).indicator 1)).adjMatrix = { μ : ℂ | ∃ (u : Fin l) (v : Fin m),
    metacyclicEigenvalue S_slice k₀ u v = μ } := by
  classical
  let hrep := (cyclicConjClassesEquiv hh₀_gen).symm
  have hhrep : ∀ c, ConjClasses.mk (hrep c) = c := (cyclicConjClassesEquiv hh₀_gen).apply_symm_apply
  rw [spectrum_adjMatrix_cayley_of_isSplitExtWeight (cyclicIrrep hh₀_ord hh₀_gen)
    (cyclicIrrep hk₀_ord hk₀_gen) (cyclicIrrep_pairwise_isEmpty_equiv hh₀_ord hh₀_gen)
    (natCard_fin_eq_natCard_conjClasses hh₀_ord hh₀_gen) (cyclicIrrep_unitary hh₀_ord hh₀_gen)
    (cyclicIrrep_pairwise_isEmpty_equiv hk₀_ord hk₀_gen)
    (natCard_fin_eq_natCard_conjClasses hk₀_ord hk₀_gen) (cyclicIrrep_unitary hk₀_ord hk₀_gen) hHK
    hhrep (metacyclicConnSet_indicator_isSplitExtWeight hHK hk₀_gen hh₀_ord hh₀_gen hSlice)]
  ext μ; simp only [Set.mem_ofPred_eq,
    splitExtEigenvalue_eq_metacyclicEigenvalue hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen hhrep hSlice]
/-- **Corollary 3.3 — Eigenspaces (`\label{col33}`, `lines 185–186`)**: deduced directly from
Theorem 3.1 (`eigenspace_adjMatrix_cayley_of_isSplitExtWeight`). -/
theorem eigenspace_adjMatrix_cayley_metacyclicConnSet [DecidableEq G] {S_slice : Fin l → Set K}
    (hSlice : ∀ (t : Fin l) (x : K), x ∈ S_slice t → (⟨(h₀ : G) * (x : G) * (h₀ : G)⁻¹,
    hKN.conj_mem x.1 x.2 (h₀ : G)⟩ : K) ∈ S_slice t) (μ : ℂ) : Module.End.eigenspace
    (ColorGraph.cayley G ((metacyclicConnSet h₀ S_slice).indicator 1)).adjMatrix.toLin' μ =
    Submodule.span ℂ { w : G → ℂ | ∃ (u : Fin l) (v : Fin m), metacyclicEigenvalue S_slice k₀ u v
    = μ ∧ w = metacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen u v } := by
  classical
  let hrep := (cyclicConjClassesEquiv hh₀_gen).symm
  have hhrep : ∀ c, ConjClasses.mk (hrep c) = c := (cyclicConjClassesEquiv hh₀_gen).apply_symm_apply
  rw [eigenspace_adjMatrix_cayley_of_isSplitExtWeight (cyclicIrrep hh₀_ord hh₀_gen)
    (cyclicIrrep hk₀_ord hk₀_gen) (cyclicIrrep_pairwise_isEmpty_equiv hh₀_ord hh₀_gen)
    (natCard_fin_eq_natCard_conjClasses hh₀_ord hh₀_gen) (cyclicIrrep_unitary hh₀_ord hh₀_gen)
    (cyclicIrrep_pairwise_isEmpty_equiv hk₀_ord hk₀_gen)
    (natCard_fin_eq_natCard_conjClasses hk₀_ord hk₀_gen) (cyclicIrrep_unitary hk₀_ord hk₀_gen)
    (fun (_ : Fin l) ↦ EuclideanSpace.basisFun (Fin 1) ℂ)
    (fun (_ : Fin m) ↦ EuclideanSpace.basisFun (Fin 1) ℂ) hHK hhrep
    (metacyclicConnSet_indicator_isSplitExtWeight hHK hk₀_gen hh₀_ord hh₀_gen hSlice) μ]
  congr 1; ext w; simp only [Set.mem_ofPred_eq,
    splitExtEigenvalue_eq_metacyclicEigenvalue hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen hhrep hSlice,
    splitExtEigenvector_eq_metacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen]
  exact ⟨fun ⟨u, v, _, _, _, _, hμ, hw⟩ ↦ ⟨u, v, hμ, hw⟩,
    fun ⟨u, v, hμ, hw⟩ ↦ ⟨u, v, 0, 0, 0, 0, hμ, hw⟩⟩
/-- Undirected `SimpleGraph.rightCayley` spectrum for Corollary 3.3 when `S⁻¹ = S` and `1 ∉ S`. -/
theorem spectrum_adjMatrix_rightCayley_metacyclicConnSet [DecidableEq G] {S_slice : Fin l → Set K}
    (hSlice : ∀ (t : Fin l) (x : K), x ∈ S_slice t → (⟨(h₀ : G) * (x : G) * (h₀ : G)⁻¹,
    hKN.conj_mem x.1 x.2 (h₀ : G)⟩ : K) ∈ S_slice t) (hSymm : (metacyclicConnSet h₀ S_slice)⁻¹ =
    metacyclicConnSet h₀ S_slice) (h1 : (1 : G) ∉ metacyclicConnSet h₀ S_slice) [DecidableRel
    (SimpleGraph.rightCayley (metacyclicConnSet h₀ S_slice)).Adj] : spectrum ℂ
    ((SimpleGraph.rightCayley (metacyclicConnSet h₀ S_slice)).adjMatrix ℂ) = { μ : ℂ | ∃ (u : Fin
    l) (v : Fin m), metacyclicEigenvalue S_slice k₀ u v = μ } := by
  rw [adjMatrix_rightCayley_eq_adjMatrix_cayley hSymm h1]
  exact spectrum_adjMatrix_cayley_metacyclicConnSet hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen hSlice
/-- Undirected `SimpleGraph.rightCayley` eigenspaces for Corollary 3.3 when `S⁻¹ = S`, `1 ∉ S`. -/
theorem eigenspace_adjMatrix_rightCayley_metacyclicConnSet [DecidableEq G] {S_slice : Fin l → Set
    K} (hSlice : ∀ (t : Fin l) (x : K), x ∈ S_slice t → (⟨(h₀ : G) * (x : G) * (h₀ : G)⁻¹,
    hKN.conj_mem x.1 x.2 (h₀ : G)⟩ : K) ∈ S_slice t) (hSymm : (metacyclicConnSet h₀ S_slice)⁻¹ =
    metacyclicConnSet h₀ S_slice) (h1 : (1 : G) ∉ metacyclicConnSet h₀ S_slice) [DecidableRel
    (SimpleGraph.rightCayley (metacyclicConnSet h₀ S_slice)).Adj] (μ : ℂ) : Module.End.eigenspace
    ((SimpleGraph.rightCayley (metacyclicConnSet h₀ S_slice)).adjMatrix ℂ).toLin' μ =
    Submodule.span ℂ { w : G → ℂ | ∃ (u : Fin l) (v : Fin m), metacyclicEigenvalue S_slice k₀ u v
    = μ ∧ w = metacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen u v } := by
  rw [adjMatrix_rightCayley_eq_adjMatrix_cayley hSymm h1]
  exact eigenspace_adjMatrix_cayley_metacyclicConnSet hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen hSlice μ
/-- Left-invariant `SimpleGraph.mulCayley` spectrum for Corollary 3.3 when `S⁻¹ = S`, `1 ∉ S`. -/
theorem spectrum_adjMatrix_mulCayley_metacyclicConnSet [DecidableEq G] {S_slice : Fin l → Set K}
    (hSlice : ∀ (t : Fin l) (x : K), x ∈ S_slice t → (⟨(h₀ : G) * (x : G) * (h₀ : G)⁻¹,
    hKN.conj_mem x.1 x.2 (h₀ : G)⟩ : K) ∈ S_slice t) (hSymm : (metacyclicConnSet h₀ S_slice)⁻¹ =
    metacyclicConnSet h₀ S_slice) (h1 : (1 : G) ∉ metacyclicConnSet h₀ S_slice) [DecidableRel
    (SimpleGraph.mulCayley (metacyclicConnSet h₀ S_slice)).Adj] : spectrum ℂ ((SimpleGraph.mulCayley
    (metacyclicConnSet h₀ S_slice)).adjMatrix ℂ) = { μ : ℂ | ∃ (u : Fin l) (v : Fin m),
    metacyclicEigenvalue S_slice k₀ u v = μ } := by
  rw [spectrum_adjMatrix_mulCayley_eq_spectrum_cayley hSymm h1]
  exact spectrum_adjMatrix_cayley_metacyclicConnSet hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen hSlice
end FiniteInternal
end InternalMetacyclic

/-! ### 3. Specialization to Canonical `SplitMetacyclicGroup m l u₀ hu₀` -/
section CanonicalSplitMetacyclic
private lemma orderOf_ofAdd_one_zmod (n : ℕ) :
    orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
  change addOrderOf (1 : ZMod n) = n; simp
private lemma zpowers_ofAdd_one_zmod (n : ℕ) [NeZero n] :
    Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod n)) = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [Subgroup.mem_zpowers_iff]
  exact ⟨((Multiplicative.toAdd x).val : ℤ), Multiplicative.toAdd.injective (by simp)⟩

variable (m l : ℕ) (u₀ : (ZMod m)ˣ) (hu₀ : u₀ ^ l = 1)
/-- Canonical acting cyclic subgroup `SemidirectProduct.inr.range` in `SplitMetacyclicGroup`. -/
def splitMetacyclicActingSubgroup : Subgroup (SplitMetacyclicGroup m l u₀ hu₀) :=
  (SemidirectProduct.inr (φ := SplitMetacyclicGroup.action m l u₀ hu₀)).range
/-- Definitional formula for `splitMetacyclicActingSubgroup`. -/
theorem splitMetacyclicActingSubgroup_def : splitMetacyclicActingSubgroup m l u₀ hu₀ =
    (SemidirectProduct.inr (φ := SplitMetacyclicGroup.action m l u₀ hu₀)).range := (rfl)
/-- `splitMetacyclicActingSubgroup` is a left complement to `SplitMetacyclicGroup.baseSubgroup`. -/
theorem isComplement_splitMetacyclic : Subgroup.IsComplement (splitMetacyclicActingSubgroup m l u₀
    hu₀ : Set (SplitMetacyclicGroup m l u₀ hu₀)) (SplitMetacyclicGroup.baseSubgroup m l u₀ hu₀ :
    Set (SplitMetacyclicGroup m l u₀ hu₀)) := by
  rw [splitMetacyclicActingSubgroup_def, SplitMetacyclicGroup.baseSubgroup_eq_range_inl]
  exact isComplement_range_inr_range_inl (SplitMetacyclicGroup.action m l u₀ hu₀)
/-- Canonical generator `a = (1, 0)` of `SplitMetacyclicGroup.baseSubgroup m l u₀ hu₀`. -/
def splitMetacyclicBaseGen : SplitMetacyclicGroup.baseSubgroup m l u₀ hu₀ :=
  ⟨SplitMetacyclicGroup.a m l u₀ hu₀, by simp [SplitMetacyclicGroup.a_def]⟩
@[simp, grind =] theorem coe_splitMetacyclicBaseGen : (splitMetacyclicBaseGen m l u₀ hu₀ :
    SplitMetacyclicGroup m l u₀ hu₀) = SplitMetacyclicGroup.a m l u₀ hu₀ := (rfl)
/-- Canonical generator `s = (0, 1)` of `splitMetacyclicActingSubgroup m l u₀ hu₀`. -/
def splitMetacyclicActingGen : splitMetacyclicActingSubgroup m l u₀ hu₀ :=
  ⟨SplitMetacyclicGroup.s m l u₀ hu₀, Multiplicative.ofAdd 1, rfl⟩
@[simp, grind =] theorem coe_splitMetacyclicActingGen : (splitMetacyclicActingGen m l u₀ hu₀ :
    SplitMetacyclicGroup m l u₀ hu₀) = SplitMetacyclicGroup.s m l u₀ hu₀ := (rfl)
/-- `splitMetacyclicBaseGen` has order `m`. -/
theorem orderOf_splitMetacyclicBaseGen :
    orderOf (splitMetacyclicBaseGen m l u₀ hu₀) = m := by
  rw [← orderOf_injective (SplitMetacyclicGroup.baseSubgroupMulEquiv m l u₀ hu₀).toMonoidHom
    (SplitMetacyclicGroup.baseSubgroupMulEquiv m l u₀ hu₀).injective,
    show (SplitMetacyclicGroup.baseSubgroupMulEquiv m l u₀ hu₀).toMonoidHom
      (splitMetacyclicBaseGen m l u₀ hu₀) = Multiplicative.ofAdd (1 : ZMod m) from rfl,
    orderOf_ofAdd_one_zmod]
/-- `splitMetacyclicBaseGen` generates `SplitMetacyclicGroup.baseSubgroup m l u₀ hu₀`. -/
theorem zpowers_splitMetacyclicBaseGen [NeZero m] :
    Subgroup.zpowers (splitMetacyclicBaseGen m l u₀ hu₀) = ⊤ := by
  rw [eq_top_iff]; intro x _
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (by rw [zpowers_ofAdd_one_zmod]; trivial :
    SplitMetacyclicGroup.baseSubgroupMulEquiv m l u₀ hu₀ x ∈
      Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod m)))
  exact Subgroup.mem_zpowers_iff.mpr ⟨z, (SplitMetacyclicGroup.baseSubgroupMulEquiv m l u₀
    hu₀).injective (by rwa [map_zpow])⟩
/-- `splitMetacyclicActingGen` has order `l`. -/
theorem orderOf_splitMetacyclicActingGen :
    orderOf (splitMetacyclicActingGen m l u₀ hu₀) = l := by
  let eH : Multiplicative (ZMod l) ≃* splitMetacyclicActingSubgroup m l u₀ hu₀ :=
    MonoidHom.ofInjective SemidirectProduct.inr_injective
  rw [show splitMetacyclicActingGen m l u₀ hu₀ = eH.toMonoidHom (Multiplicative.ofAdd 1) from rfl,
    orderOf_injective eH.toMonoidHom eH.injective, orderOf_ofAdd_one_zmod]
/-- `splitMetacyclicActingGen` generates `splitMetacyclicActingSubgroup m l u₀ hu₀`. -/
theorem zpowers_splitMetacyclicActingGen [NeZero l] :
    Subgroup.zpowers (splitMetacyclicActingGen m l u₀ hu₀) = ⊤ := by
  let eH : Multiplicative (ZMod l) ≃* splitMetacyclicActingSubgroup m l u₀ hu₀ :=
    MonoidHom.ofInjective SemidirectProduct.inr_injective
  rw [eq_top_iff]; intro x _
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (by rw [zpowers_ofAdd_one_zmod]; trivial :
    eH.symm x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod l)))
  refine Subgroup.mem_zpowers_iff.mpr ⟨z, eH.symm.injective ?_⟩
  have hgen : eH.symm (splitMetacyclicActingGen m l u₀ hu₀) = Multiplicative.ofAdd (1 : ZMod l) :=
    eH.symm_apply_apply (Multiplicative.ofAdd (1 : ZMod l))
  rw [map_zpow, hgen]; exact hz

section NonzeroOrders
variable [NeZero m] [NeZero l]
/-- **Corollary 3.3 on `SplitMetacyclicGroup m l u₀ hu₀` — Spectrum (`\label{col33}`)**. -/
theorem splitMetacyclicGroup_cayley_spectrum {S_slice : Fin l → Set
    (SplitMetacyclicGroup.baseSubgroup m l u₀ hu₀)} (hSlice : ∀ (t : Fin l) (x :
    SplitMetacyclicGroup.baseSubgroup m l u₀ hu₀), x ∈ S_slice t → (⟨SplitMetacyclicGroup.s m l u₀
    hu₀ * (x : SplitMetacyclicGroup m l u₀ hu₀) * (SplitMetacyclicGroup.s m l u₀ hu₀)⁻¹,
    (SplitMetacyclicGroup.normal_baseSubgroup m l u₀ hu₀).conj_mem x.1 x.2 _⟩ :
    SplitMetacyclicGroup.baseSubgroup m l u₀ hu₀) ∈ S_slice t) : spectrum ℂ (ColorGraph.cayley
    (SplitMetacyclicGroup m l u₀ hu₀) ((metacyclicConnSet (splitMetacyclicActingGen m l u₀ hu₀)
    S_slice).indicator 1)).adjMatrix = { μ : ℂ | ∃ (u : Fin l) (v : Fin m), metacyclicEigenvalue
    S_slice (splitMetacyclicBaseGen m l u₀ hu₀) u v = μ } :=
  spectrum_adjMatrix_cayley_metacyclicConnSet (isComplement_splitMetacyclic m l u₀ hu₀)
    (orderOf_splitMetacyclicBaseGen m l u₀ hu₀) (zpowers_splitMetacyclicBaseGen m l u₀ hu₀)
    (orderOf_splitMetacyclicActingGen m l u₀ hu₀) (zpowers_splitMetacyclicActingGen m l u₀ hu₀)
    hSlice
/-- **Corollary 3.3 on `SplitMetacyclicGroup m l u₀ hu₀` — Eigenspaces (`\label{col33}`)**. -/
theorem splitMetacyclicGroup_cayley_eigenspace {S_slice : Fin l → Set
    (SplitMetacyclicGroup.baseSubgroup m l u₀ hu₀)} (hSlice : ∀ (t : Fin l) (x :
    SplitMetacyclicGroup.baseSubgroup m l u₀ hu₀), x ∈ S_slice t → (⟨SplitMetacyclicGroup.s m l u₀
    hu₀ * (x : SplitMetacyclicGroup m l u₀ hu₀) * (SplitMetacyclicGroup.s m l u₀ hu₀)⁻¹,
    (SplitMetacyclicGroup.normal_baseSubgroup m l u₀ hu₀).conj_mem x.1 x.2 _⟩ :
    SplitMetacyclicGroup.baseSubgroup m l u₀ hu₀) ∈ S_slice t) (μ : ℂ) : Module.End.eigenspace
    (ColorGraph.cayley (SplitMetacyclicGroup m l u₀ hu₀) ((metacyclicConnSet
    (splitMetacyclicActingGen m l u₀ hu₀) S_slice).indicator 1)).adjMatrix.toLin' μ =
    Submodule.span ℂ { w : SplitMetacyclicGroup m l u₀ hu₀ → ℂ | ∃ (u : Fin l) (v : Fin m),
    metacyclicEigenvalue S_slice (splitMetacyclicBaseGen m l u₀ hu₀) u v = μ ∧ w =
    metacyclicEigenvector (isComplement_splitMetacyclic m l u₀ hu₀) (orderOf_splitMetacyclicBaseGen
    m l u₀ hu₀) (zpowers_splitMetacyclicBaseGen m l u₀ hu₀) (orderOf_splitMetacyclicActingGen m l u₀
    hu₀) (zpowers_splitMetacyclicActingGen m l u₀ hu₀) u v } :=
  eigenspace_adjMatrix_cayley_metacyclicConnSet (isComplement_splitMetacyclic m l u₀ hu₀)
    (orderOf_splitMetacyclicBaseGen m l u₀ hu₀) (zpowers_splitMetacyclicBaseGen m l u₀ hu₀)
    (orderOf_splitMetacyclicActingGen m l u₀ hu₀) (zpowers_splitMetacyclicActingGen m l u₀ hu₀)
    hSlice μ
/-- Undirected `SimpleGraph.rightCayley` spectrum and eigenspaces on `SplitMetacyclicGroup`. -/
theorem splitMetacyclicGroup_rightCayley_spectrum_and_eigenspace {S_slice : Fin l → Set
    (SplitMetacyclicGroup.baseSubgroup m l u₀ hu₀)} (hSlice : ∀ (t : Fin l) (x :
    SplitMetacyclicGroup.baseSubgroup m l u₀ hu₀), x ∈ S_slice t → (⟨SplitMetacyclicGroup.s m l u₀
    hu₀ * (x : SplitMetacyclicGroup m l u₀ hu₀) * (SplitMetacyclicGroup.s m l u₀ hu₀)⁻¹,
    (SplitMetacyclicGroup.normal_baseSubgroup m l u₀ hu₀).conj_mem x.1 x.2 _⟩ :
    SplitMetacyclicGroup.baseSubgroup m l u₀ hu₀) ∈ S_slice t) (hSymm : (metacyclicConnSet
    (splitMetacyclicActingGen m l u₀ hu₀) S_slice)⁻¹ = metacyclicConnSet
    (splitMetacyclicActingGen m l u₀ hu₀) S_slice) (h1 : (1 : SplitMetacyclicGroup m l u₀ hu₀) ∉
    metacyclicConnSet (splitMetacyclicActingGen m l u₀ hu₀) S_slice) [DecidableRel
    (SimpleGraph.rightCayley (metacyclicConnSet (splitMetacyclicActingGen m l u₀ hu₀) S_slice)).Adj]
    : let S := metacyclicConnSet (splitMetacyclicActingGen m l u₀ hu₀) S_slice; spectrum ℂ
    ((SimpleGraph.rightCayley S).adjMatrix ℂ) = { μ : ℂ | ∃ (u : Fin l) (v : Fin m),
    metacyclicEigenvalue S_slice (splitMetacyclicBaseGen m l u₀ hu₀) u v = μ } ∧ ∀ μ : ℂ,
    Module.End.eigenspace ((SimpleGraph.rightCayley S).adjMatrix ℂ).toLin' μ = Submodule.span ℂ {
    w : SplitMetacyclicGroup m l u₀ hu₀ → ℂ | ∃ (u : Fin l) (v : Fin m), metacyclicEigenvalue
    S_slice (splitMetacyclicBaseGen m l u₀ hu₀) u v = μ ∧ w = metacyclicEigenvector
    (isComplement_splitMetacyclic m l u₀ hu₀) (orderOf_splitMetacyclicBaseGen m l u₀ hu₀)
    (zpowers_splitMetacyclicBaseGen m l u₀ hu₀) (orderOf_splitMetacyclicActingGen m l u₀ hu₀)
    (zpowers_splitMetacyclicActingGen m l u₀ hu₀) u v } :=
  ⟨by rw [adjMatrix_rightCayley_eq_adjMatrix_cayley hSymm h1]
      exact splitMetacyclicGroup_cayley_spectrum m l u₀ hu₀ hSlice,
   fun μ ↦ by
      rw [adjMatrix_rightCayley_eq_adjMatrix_cayley hSymm h1]
      exact splitMetacyclicGroup_cayley_eigenspace m l u₀ hu₀ hSlice μ⟩
end NonzeroOrders
end CanonicalSplitMetacyclic

/-! ### 4. Remark 3.4 and Non-Abelian $F_{20} = C_5 \rtimes C_4$ Witness (`\label{rem34}`) -/
section Remark34
variable {G : Type*} [Group G]

/-- Connection set $S = (K \setminus \{1\}) \cup \{h_0, h_0^{-1}\}$ of Remark 3.4 (`line 190`). -/
def rem34ConnSet (K : Subgroup G) {H : Subgroup G} (h₀ : H) : Set G :=
  ((K : Set G) \ {1}) ∪ {(h₀ : G), (h₀ : G)⁻¹}
/-- Definitional formula for `rem34ConnSet`. -/
theorem rem34ConnSet_def (K : Subgroup G) {H : Subgroup G} (h₀ : H) :
    rem34ConnSet K h₀ = ((K : Set G) \ {1}) ∪ {(h₀ : G), (h₀ : G)⁻¹} := (rfl)
/-- Slice decomposition of `rem34ConnSet`: $S_0 = K \setminus \{1\}$, $S_1 = S_{l-1} = \{1\}$,
and $S_t = \emptyset$ otherwise. -/
def rem34Slices (K : Subgroup G) (l : ℕ) (t : Fin l) : Set K :=
  if t.1 = 0 then Set.univ \ {1} else if t.1 = 1 ∨ t.1 = l - 1 then {1} else ∅
/-- Definitional formula for `rem34Slices`. -/
theorem rem34Slices_def (K : Subgroup G) (l : ℕ) (t : Fin l) : rem34Slices K l t =
    if t.1 = 0 then Set.univ \ {1} else if t.1 = 1 ∨ t.1 = l - 1 then {1} else ∅ := (rfl)
/-- Every slice of `rem34Slices` is closed under conjugation by `h₀`. -/
theorem rem34Slices_conj_mem {K H : Subgroup G} [hKN : K.Normal] (h₀ : H) (l : ℕ) (t : Fin l)
    (x : K) (hx : x ∈ rem34Slices K l t) : (⟨(h₀ : G) * (x : G) * (h₀ : G)⁻¹, hKN.conj_mem x.1 x.2
    (h₀ : G)⟩ : K) ∈ rem34Slices K l t := by
  rw [rem34Slices_def] at hx ⊢; split_ifs at hx ⊢
  · refine ⟨trivial, fun heq ↦ hx.2 (Subtype.ext ?_)⟩
    have hcoe : (h₀ : G) * (x : G) * (h₀ : G)⁻¹ = 1 := congrArg Subtype.val heq
    calc (x : G) = (h₀ : G)⁻¹ * ((h₀ : G) * (x : G) * (h₀ : G)⁻¹) * (h₀ : G) := by group
      _ = 1 := by rw [hcoe]; group
  · rw [Set.mem_singleton_iff] at hx ⊢; subst hx; ext; simp
  · exact False.elim hx

private lemma k0_pow_sub_one_ne_one {K : Subgroup G} {m r : ℕ} {k₀ : K} (hk₀_ord : orderOf k₀ = m)
    (hr1 : 1 < r) (hrm : r < m) : k₀ ^ (r - 1) ≠ 1 := fun hpow ↦ by
  have hz := Nat.eq_zero_of_dvd_of_lt (hk₀_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow) (by omega)
  omega
/-- Under Remark 3.4's hypotheses (`h₀ * k₀ * h₀⁻¹ = k₀ ^ r`, `1 < r < m`), `3 ≤ m` and `2 ≤ l`. -/
theorem rem34_three_le_m_and_two_le_l {K H : Subgroup G} {m l r : ℕ} [NeZero l] {k₀ : K}
    (hk₀_ord : orderOf k₀ = m) {h₀ : H} (hh₀_ord : orderOf h₀ = l)
    (hconj : (h₀ : G) * (k₀ : G) * (h₀ : G)⁻¹ = (k₀ : G) ^ r) (hr1 : 1 < r) (hrm : r < m) :
    3 ≤ m ∧ 2 ≤ l := by
  refine ⟨by omega, ?_⟩; by_contra hlt
  have hh0_one : h₀ = 1 := orderOf_eq_one_iff.mp (hh₀_ord.trans (by have := NeZero.pos l; omega))
  have hkr : k₀ ^ r = k₀ := Subtype.ext (by
    simpa only [SubmonoidClass.coe_pow] using
      (by rw [← hconj, hh0_one, Subgroup.coe_one, one_mul, inv_one, mul_one] :
        (k₀ : G) ^ r = k₀))
  exact k0_pow_sub_one_ne_one hk₀_ord hr1 hrm (mul_right_cancel (by
    rw [← pow_succ, show r - 1 + 1 = r by omega, hkr, one_mul]))
/-- When `2 ≤ l` and `orderOf h₀ = l`, `metacyclicConnSet h₀ (rem34Slices K l) = rem34ConnSet K
h₀`. -/
theorem metacyclicConnSet_rem34Slices_eq {K H : Subgroup G} {l : ℕ} {h₀ : H}
    (hh₀_ord : orderOf h₀ = l) (hl2 : 2 ≤ l) :
    metacyclicConnSet h₀ (rem34Slices K l) = rem34ConnSet K h₀ := by
  have hh_pow_l : (h₀ : G) ^ l = 1 := by
    have hH : ((h₀ ^ l : H) : G) = ((1 : H) : G) :=
      congrArg (Subtype.val : H → G) (hh₀_ord ▸ pow_orderOf_eq_one h₀)
    simpa only [SubmonoidClass.coe_pow, Subgroup.coe_one] using hH
  have hh_pred : (h₀ : G) ^ (l - 1) = (h₀ : G)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← pow_succ, show l - 1 + 1 = l by omega, hh_pow_l])
  ext g; rw [mem_metacyclicConnSet_iff, rem34ConnSet_def]; constructor
  · rintro ⟨t, x, hx, rfl⟩; rw [rem34Slices_def] at hx; split_ifs at hx with h0 h1
    · left; rw [h0, pow_zero, one_mul]; exact ⟨x.2, fun hg1 ↦ hx.2 (Subtype.ext hg1)⟩
    · right; rw [Set.mem_singleton_iff] at hx; subst hx; rw [Subgroup.coe_one, mul_one]
      rcases h1 with ht1 | htl
      · rw [ht1, pow_one]; exact Or.inl rfl
      · rw [htl, hh_pred]; exact Or.inr rfl
    · exact False.elim hx
  · rintro (⟨hgK, hg1⟩ | rfl | rfl)
    · refine ⟨⟨0, by omega⟩, ⟨g, hgK⟩, ?_, by simp⟩
      simp only [rem34Slices_def, ↓reduceIte, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
        true_and]
      exact fun h ↦ hg1 (congrArg Subtype.val h)
    · exact ⟨⟨1, by omega⟩, 1, by simp [rem34Slices_def], by simp⟩
    · exact ⟨⟨l - 1, by omega⟩, 1, by simp [rem34Slices_def, show l - 1 ≠ 0 by omega],
        by simp [hh_pred]⟩
/-- `rem34ConnSet K h₀` is symmetric (`S⁻¹ = S`). -/
theorem rem34ConnSet_inv (K : Subgroup G) {H : Subgroup G} (h₀ : H) :
    (rem34ConnSet K h₀)⁻¹ = rem34ConnSet K h₀ := by
  have hsub : ∀ x ∈ rem34ConnSet K h₀, x⁻¹ ∈ rem34ConnSet K h₀ := by
    rintro x (⟨hxK, hx1⟩ | rfl | rfl)
    · exact Or.inl ⟨K.inv_mem hxK, inv_ne_one.mpr hx1⟩
    · exact Or.inr (Or.inr rfl)
    · rw [inv_inv]; exact Or.inr (Or.inl rfl)
  ext x; exact ⟨fun hx ↦ inv_inv x ▸ hsub x⁻¹ hx, hsub x⟩
/-- When `2 ≤ l` and `orderOf h₀ = l`, `(1 : G) ∉ rem34ConnSet K h₀`. -/
theorem one_notMem_rem34ConnSet (K : Subgroup G) {H : Subgroup G} {l : ℕ} {h₀ : H}
    (hh₀_ord : orderOf h₀ = l) (hl2 : 2 ≤ l) : (1 : G) ∉ rem34ConnSet K h₀ := by
  have hh0_ne : (h₀ : G) ≠ 1 := fun h1 ↦ by
    have := congrArg orderOf (Subtype.ext h1 : h₀ = 1); rw [orderOf_one, hh₀_ord] at this; omega
  rintro (⟨_, h1⟩ | h1 | h1)
  exacts [h1 rfl, hh0_ne h1.symm, hh0_ne (inv_eq_one.mp h1.symm)]
/-- Under Remark 3.4's hypotheses, `rem34ConnSet K h₀` generates `G`. -/
theorem closure_rem34ConnSet_eq_top {K H : Subgroup G} {m : ℕ} (hHK : Subgroup.IsComplement (H :
    Set G) (K : Set G)) {k₀ : K} (hk₀_ord : orderOf k₀ = m) (hk₀_gen : Subgroup.zpowers k₀ = ⊤)
    (hm3 : 3 ≤ m) {h₀ : H} (hh₀_gen : Subgroup.zpowers h₀ = ⊤) : Subgroup.closure (rem34ConnSet K
    h₀) = ⊤ := by
  have hk0_ne : (k₀ : G) ≠ 1 := fun h1 ↦ by
    have := congrArg orderOf (Subtype.ext h1 : k₀ = 1); rw [orderOf_one, hk₀_ord] at this; omega
  have hk0_mem : (k₀ : G) ∈ Subgroup.closure (rem34ConnSet K h₀) :=
    Subgroup.subset_closure (Or.inl ⟨k₀.2, hk0_ne⟩)
  have hh0_mem : (h₀ : G) ∈ Subgroup.closure (rem34ConnSet K h₀) :=
    Subgroup.subset_closure (Or.inr (Or.inl rfl))
  rw [eq_top_iff]; intro g _
  let h₁ := (complementProdEquiv hHK g).1; let k₁ := (complementProdEquiv hHK g).2
  have hg : (h₁ : G) * k₁ = g := (complementProdEquiv hHK).injective (complementProdEquiv_mul ..)
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hh₀_gen.symm ▸ Subgroup.mem_top h₁)
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (hk₀_gen.symm ▸ Subgroup.mem_top k₁)
  rw [← hg, show (h₁ : G) = (h₀ : G) ^ a by
      simpa only [Subgroup.coe_zpow] using congrArg (Subtype.val : H → G) ha.symm,
    show (k₁ : G) = (k₀ : G) ^ b by
      simpa only [Subgroup.coe_zpow] using congrArg (Subtype.val : K → G) hb.symm]
  exact mul_mem (zpow_mem hh0_mem a) (zpow_mem hk0_mem b)
/-- Under Remark 3.4's hypotheses, `SimpleGraph.rightCayley (rem34ConnSet K h₀)` is connected. -/
theorem connected_rightCayley_rem34ConnSet {K H : Subgroup G} {m : ℕ} (hHK : Subgroup.IsComplement
    (H : Set G) (K : Set G)) {k₀ : K} (hk₀_ord : orderOf k₀ = m) (hk₀_gen : Subgroup.zpowers k₀ = ⊤)
    (hm3 : 3 ≤ m) {h₀ : H} (hh₀_gen : Subgroup.zpowers h₀ = ⊤) : (SimpleGraph.rightCayley
    (rem34ConnSet K h₀)).Connected :=
  (connected_rightCayley_iff _).mpr (closure_rem34ConnSet_eq_top hHK hk₀_ord hk₀_gen hm3 hh₀_gen)
/-- Paper's exact conjugation identity $k_0^r h_0 k_0^{-r} = h_0 k_0^{1-r}$ (`line 190`). -/
theorem rem34_conj_pow_r_eq {K H : Subgroup G} {r : ℕ} {k₀ : K} {h₀ : H}
    (hconj : (h₀ : G) * (k₀ : G) * (h₀ : G)⁻¹ = (k₀ : G) ^ r) :
    ((k₀ : G) ^ r) * (h₀ : G) * ((k₀ : G) ^ r)⁻¹ = (h₀ : G) * ((k₀ : G) ^ ((1 : ℤ) - (r : ℤ))) :=
  calc ((k₀ : G) ^ r) * h₀ * ((k₀ : G) ^ r)⁻¹
        = ((h₀ : G) * k₀) * ((k₀ : G) ^ r)⁻¹ := by rw [show (k₀ : G) ^ r * h₀ = h₀ * k₀ by
          rw [← hconj]; group]
    _ = (h₀ : G) * ((k₀ : G) ^ (1 : ℤ) * ((k₀ : G) ^ (r : ℤ))⁻¹) := by
          simp [zpow_natCast, mul_assoc]
    _ = (h₀ : G) * ((k₀ : G) ^ ((1 : ℤ) - r)) := by rw [← zpow_sub]
/-- Paper's exact non-membership $h_0 k_0^{1-r} \notin S$ (`main.tex` `line 190`). -/
theorem rem34_conj_pow_r_notMem {K H : Subgroup G} {m l r : ℕ} [NeZero l]
    (hHK : Subgroup.IsComplement (H : Set G) (K : Set G)) {k₀ : K} (hk₀_ord : orderOf k₀ = m)
    {h₀ : H} (hh₀_ord : orderOf h₀ = l) (hconj : (h₀ : G) * (k₀ : G) * (h₀ : G)⁻¹ = (k₀ : G) ^ r)
    (hr1 : 1 < r) (hrm : r < m) : (h₀ : G) * ((k₀ : G) ^ ((1 : ℤ) - (r : ℤ))) ∉ rem34ConnSet K h₀ :=
  by
    obtain ⟨_, hl2⟩ := rem34_three_le_m_and_two_le_l hk₀_ord hh₀_ord hconj hr1 hrm
    let x₁ : K := k₀ ^ ((1 : ℤ) - r)
    have hx₁_ne : x₁ ≠ 1 := fun hx1 ↦ k0_pow_sub_one_ne_one hk₀_ord hr1 hrm (by
      rw [show k₀ ^ (r - 1) = x₁⁻¹ by
        dsimp only [x₁]; rw [← zpow_neg, show -((1 : ℤ) - r) = ((r - 1 : ℕ) : ℤ) by omega,
          zpow_natCast], hx1, inv_one])
    rw [show (h₀ : G) * ((k₀ : G) ^ ((1 : ℤ) - r)) = (h₀ : G) * x₁ by simp [x₁], rem34ConnSet_def]
    rintro (⟨hmemK, _⟩ | heq_h | heq_hinv)
    · have hp := congrArg (complementProdEquiv hHK)
        (by simp : (h₀ : G) * x₁ = ((1 : H) : G) * (⟨(h₀ : G) * x₁, hmemK⟩ : K))
      rw [complementProdEquiv_mul, complementProdEquiv_mul, Prod.mk.injEq] at hp
      have hl1 : l = 1 := by rw [← hh₀_ord, hp.1, orderOf_one]
      omega
    · have hp := congrArg (complementProdEquiv hHK)
        (by simpa using heq_h : (h₀ : G) * x₁ = (h₀ : G) * (1 : K))
      rw [complementProdEquiv_mul, complementProdEquiv_mul, Prod.mk.injEq] at hp; exact hx₁_ne hp.2
    · have hp := congrArg (complementProdEquiv hHK)
        (by simpa using heq_hinv : (h₀ : G) * x₁ = ((h₀⁻¹ : H) : G) * (1 : K))
      rw [complementProdEquiv_mul, complementProdEquiv_mul, Prod.mk.injEq] at hp; exact hx₁_ne hp.2
/-- Under Remark 3.4's hypotheses, `(rem34ConnSet K h₀).indicator 1` is not a class function. -/
theorem rem34ConnSet_indicator_not_mem_classFunction {K H : Subgroup G} {m l r : ℕ} [NeZero l]
    (hHK : Subgroup.IsComplement (H : Set G) (K : Set G)) {k₀ : K} (hk₀_ord : orderOf k₀ = m)
    {h₀ : H} (hh₀_ord : orderOf h₀ = l) (hconj : (h₀ : G) * (k₀ : G) * (h₀ : G)⁻¹ = (k₀ : G) ^ r)
    (hr1 : 1 < r) (hrm : r < m) : (rem34ConnSet K h₀).indicator (1 : G → ℂ) ∉
    TauCeti.ClassFunction ℂ G := by
  rw [ColorGraph.indicator_one_mem_classFunction_iff]; intro hnorm
  have hcm := hnorm ((k₀ : G) ^ r) h₀ (Or.inr (Or.inl rfl)); rw [rem34_conj_pow_r_eq hconj] at hcm
  exact rem34_conj_pow_r_notMem hHK hk₀_ord hh₀_ord hconj hr1 hrm hcm
/-- **Remark 3.4 (`\label{rem34}`, `lines 189–191`)**: $S = (K \setminus \{1\}) \cup \{h_0,
h_0^{-1}\}$ yields a connected loopless undirected non-normal Cayley graph satisfying Corollary 3.3.
-/
theorem rem34_rightCayley_spectrum_and_eigenspace [Fintype G] [DecidableEq G] {K H : Subgroup G}
    [K.Normal] {m l r : ℕ} (hHK : Subgroup.IsComplement (H : Set G) (K : Set G)) {k₀ : K} (hk₀_ord :
    orderOf k₀ = m) (hk₀_gen : Subgroup.zpowers k₀ = ⊤) {h₀ : H} (hh₀_ord : orderOf h₀ = l)
    (hh₀_gen : Subgroup.zpowers h₀ = ⊤) (hconj : (h₀ : G) * (k₀ : G) * (h₀ : G)⁻¹ = (k₀ : G) ^ r)
    (hr1 : 1 < r) (hrm : r < m) [DecidableRel (SimpleGraph.rightCayley (rem34ConnSet K h₀)).Adj] :
    have : NeZero m := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (lt_trans hr1 hrm))⟩
    have : NeZero l := ⟨(hh₀_ord ▸ orderOf_pos h₀).ne'⟩
    3 ≤ m ∧ 2 ≤ l ∧ (rem34ConnSet K h₀)⁻¹ = rem34ConnSet K h₀ ∧ (1 : G) ∉ rem34ConnSet K h₀ ∧
      (SimpleGraph.rightCayley (rem34ConnSet K h₀)).Connected ∧ IsSplitExtWeight K H ((rem34ConnSet
      K h₀).indicator 1) ∧ (rem34ConnSet K h₀).indicator (1 : G → ℂ) ∉ TauCeti.ClassFunction ℂ G ∧
      spectrum ℂ ((SimpleGraph.rightCayley (rem34ConnSet K h₀)).adjMatrix ℂ) = { μ : ℂ | ∃ (u : Fin
      l) (v : Fin m), metacyclicEigenvalue (rem34Slices K l) k₀ u v = μ } ∧ ∀ μ : ℂ,
      Module.End.eigenspace ((SimpleGraph.rightCayley (rem34ConnSet K h₀)).adjMatrix ℂ).toLin' μ =
      Submodule.span ℂ { w : G → ℂ | ∃ (u : Fin l) (v : Fin m), metacyclicEigenvalue (rem34Slices K
      l) k₀ u v = μ ∧ w = metacyclicEigenvector hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen u v } := by
  have : NeZero m := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (lt_trans hr1 hrm))⟩
  have : NeZero l := ⟨(hh₀_ord ▸ orderOf_pos h₀).ne'⟩
  obtain ⟨hm3, hl2⟩ := rem34_three_le_m_and_two_le_l hk₀_ord hh₀_ord hconj hr1 hrm
  have hS_eq := metacyclicConnSet_rem34Slices_eq (K := K) hh₀_ord hl2
  have hSymm := rem34ConnSet_inv K h₀; have h1 := one_notMem_rem34ConnSet K hh₀_ord hl2
  have hSlice := rem34Slices_conj_mem (K := K) h₀ l
  have hSplit : IsSplitExtWeight K H ((rem34ConnSet K h₀).indicator 1) := by
    rw [← hS_eq]; exact metacyclicConnSet_indicator_isSplitExtWeight hHK hk₀_gen hh₀_ord hh₀_gen
      hSlice
  refine ⟨hm3, hl2, hSymm, h1, connected_rightCayley_rem34ConnSet hHK hk₀_ord hk₀_gen hm3 hh₀_gen,
    hSplit, rem34ConnSet_indicator_not_mem_classFunction hHK hk₀_ord hh₀_ord hconj hr1 hrm, ?_,
    fun μ ↦ ?_⟩
  · rw [adjMatrix_rightCayley_eq_adjMatrix_cayley hSymm h1, ← hS_eq]
    exact spectrum_adjMatrix_cayley_metacyclicConnSet hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen hSlice
  · rw [adjMatrix_rightCayley_eq_adjMatrix_cayley hSymm h1, ← hS_eq]
    exact eigenspace_adjMatrix_cayley_metacyclicConnSet hHK hk₀_ord hk₀_gen hh₀_ord hh₀_gen hSlice
      μ

/-- Scaling unit $2 \in (\mathbb{Z}/5\mathbb{Z})^\times$ of order $4$ generating $F_{20}$. -/
def f20ScaleUnit : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
/-- Definitional formula for `f20ScaleUnit`. -/
theorem f20ScaleUnit_def : f20ScaleUnit = ⟨2, 3, by decide, by decide⟩ := (rfl)
@[simp, grind =] theorem val_f20ScaleUnit : (f20ScaleUnit : ZMod 5) = 2 := (rfl)
/-- `f20ScaleUnit ^ 4 = 1` in `(ZMod 5)ˣ`. -/
theorem f20ScaleUnit_pow_four : f20ScaleUnit ^ 4 = 1 := by decide

private lemma sum_fifth_roots_rem34 (v : Fin 5) :
    (∑ s ∈ (Finset.univ : Finset (Fin 5)).erase 0,
      Complex.exp (2 * Real.pi * Complex.I * (v.1 : ℂ) * (s.1 : ℂ) / ((5 : ℕ) : ℂ))) =
    if v.1 = 0 then 4 else -1 := by
  rcases eq_or_ne v.1 0 with hv0 | hv0
  · simp [hv0]
  · simp only [hv0, ↓reduceIte, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 5))]
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (v.1 : ℂ) / 5)
    have hω_ne : ω ≠ 1 := fun h1 ↦ hv0 (Nat.eq_zero_of_dvd_of_lt
      ((Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by decide)).mp h1) v.2)
    have hω5 : ω ^ 5 = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul, show (5 : ℕ) * (2 * Real.pi * Complex.I *
        (v.1 : ℂ) / 5) = 2 * Real.pi * Complex.I * (v.1 : ℂ) by push_cast; ring,
        cexp_two_pi_mul_I_nat]
    have hpow (s : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (v.1 : ℂ) * (s : ℂ) /
        ((5 : ℕ) : ℂ)) = ω ^ s := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hsum : (∑ s : Fin 5, ω ^ s.1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range]
      exact (mul_eq_zero.mp ((geom_sum_mul ω 5).trans (by rw [hω5, sub_self]))).resolve_right
        (sub_ne_zero.mpr hω_ne)
    simp_rw [hpow]; rw [hsum]; simp

private lemma sum_fourth_roots_rem34 (u : Fin 4) :
    Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) / (4 : ℂ)) +
      Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) * (3 : ℂ) / (4 : ℂ)) =
      if u.1 = 0 then 2 else if u.1 = 2 then -2 else 0 := by
  let η : ℂ := Complex.exp (Real.pi * Complex.I / 2)
  have hη2 : η ^ 2 = -1 := by
    dsimp only [η]; rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Real.pi * Complex.I / 2) =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) / (4 : ℂ)) = η ^ u.1 := by
    dsimp only [η]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have h3 : Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) * (3 : ℂ) / (4 : ℂ)) =
      η ^ (3 * u.1) := by
    dsimp only [η]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1, h3]; fin_cases u
  · simp; norm_num
  · simp; linear_combination η * hη2
  · simp; linear_combination (1 - η ^ 2 + η ^ 4) * hη2 + hη2
  · simp; linear_combination (η ^ 3 * (1 - η ^ 2 + η ^ 4)) * hη2

/-- **Concrete Non-Abelian Witness (`\label{col33}`, `\label{rem34}`)**: on $F_{20} =
\mathrm{SplitMetacyclicGroup}\;5\;4\;2$, $S = (K \setminus \{1\}) \cup \{h_0, h_0^{-1}\}$ defines a
connected non-normal Cayley graph with spectrum `{6, 4, 2, 1, -1, -3}`. -/
theorem splitMetacyclic_five_four_rem34_witness :
    let G := SplitMetacyclicGroup 5 4 f20ScaleUnit f20ScaleUnit_pow_four
    let K := SplitMetacyclicGroup.baseSubgroup 5 4 f20ScaleUnit f20ScaleUnit_pow_four
    let H := splitMetacyclicActingSubgroup 5 4 f20ScaleUnit f20ScaleUnit_pow_four
    let k₀ := splitMetacyclicBaseGen 5 4 f20ScaleUnit f20ScaleUnit_pow_four
    let h₀ := splitMetacyclicActingGen 5 4 f20ScaleUnit f20ScaleUnit_pow_four
    let S := rem34ConnSet K h₀
    let _ : DecidableRel (SimpleGraph.rightCayley S).Adj := Classical.decRel _
    ¬ IsMulCommutative G ∧ Nat.card G = 20 ∧ (h₀ : G) * (k₀ : G) * (h₀ : G)⁻¹ = (k₀ : G) ^ 2 ∧
      S⁻¹ = S ∧ (1 : G) ∉ S ∧ (SimpleGraph.rightCayley S).Connected ∧ IsSplitExtWeight K H
      (S.indicator 1) ∧ S.indicator (1 : G → ℂ) ∉ TauCeti.ClassFunction ℂ G ∧ spectrum ℂ
      ((SimpleGraph.rightCayley S).adjMatrix ℂ) = {6, 4, 2, 1, -1, -3} := by
  classical
  intro G K H k₀ h₀ S
  have hnoncomm : ¬ IsMulCommutative G := by rw [SplitMetacyclicGroup.isMulCommutative_iff]; decide
  have hcard : Nat.card G = 20 := SplitMetacyclicGroup.nat_card 5 4 f20ScaleUnit _
  have hconj : (h₀ : G) * (k₀ : G) * (h₀ : G)⁻¹ = (k₀ : G) ^ 2 := by
    rw [show (h₀ : G) = SplitMetacyclicGroup.s 5 4 f20ScaleUnit f20ScaleUnit_pow_four from rfl,
      show (k₀ : G) = SplitMetacyclicGroup.a 5 4 f20ScaleUnit f20ScaleUnit_pow_four from rfl,
      SplitMetacyclicGroup.a_def, show (1 : ZMod 5) = ((1 : ℕ) : ZMod 5) from rfl,
      SplitMetacyclicGroup.conj_s_inl, val_f20ScaleUnit, sq]
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.left_inl, SemidirectProduct.mul_left,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply]
      apply Multiplicative.toAdd.injective; simp; ring
    · simp
  have hk_ord := orderOf_splitMetacyclicBaseGen 5 4 f20ScaleUnit f20ScaleUnit_pow_four
  have hk_gen := zpowers_splitMetacyclicBaseGen 5 4 f20ScaleUnit f20ScaleUnit_pow_four
  rcases rem34_rightCayley_spectrum_and_eigenspace
    (isComplement_splitMetacyclic 5 4 f20ScaleUnit f20ScaleUnit_pow_four) hk_ord hk_gen
    (orderOf_splitMetacyclicActingGen 5 4 f20ScaleUnit f20ScaleUnit_pow_four)
    (zpowers_splitMetacyclicActingGen 5 4 f20ScaleUnit f20ScaleUnit_pow_four) hconj
    (by decide : 1 < 2) (by decide : 2 < 5) with ⟨_, _, hSymm, h1, hConn, hSplit, hNotCF, hSpec, _⟩
  refine ⟨hnoncomm, hcard, hconj, hSymm, h1, hConn, hSplit, hNotCF, ?_⟩; rw [hSpec]
  have hflt0 : Finset.univ.filter (fun s : Fin 5 ↦ k₀ ^ s.1 ∈ rem34Slices K 4 0) =
      (Finset.univ : Finset (Fin 5)).erase 0 := by
    ext s; rw [Finset.mem_filter, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true, true_and, rem34Slices_def, Fin.val_zero, ↓reduceIte,
      Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hs⟩ h0 ↦ hs (by rw [h0]; simp), fun hs ↦ ⟨trivial, fun h1 ↦
      hs ((cyclicPowEquiv hk_ord hk_gen).injective (by simpa using h1))⟩⟩
  have hflt13 (t : Fin 4) (ht : t = 1 ∨ t = 3) :
      Finset.univ.filter (fun s : Fin 5 ↦ k₀ ^ s.1 ∈ rem34Slices K 4 t) = {0} := by
    ext s
    have ht_val : t.1 ≠ 0 ∧ (t.1 = 1 ∨ t.1 = 4 - 1) := by rcases ht with rfl | rfl <;> decide
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, rem34Slices_def,
      ht_val.1, ht_val.2, ↓reduceIte, Set.mem_singleton_iff]
    exact ⟨fun hs ↦ (cyclicPowEquiv hk_ord hk_gen).injective (by simpa using hs),
      fun hs ↦ by rw [hs]; simp⟩
  have hflt2 : Finset.univ.filter (fun s : Fin 5 ↦ k₀ ^ s.1 ∈ rem34Slices K 4 2) = ∅ := by
    ext s; simp [rem34Slices_def]
  have heval (u : Fin 4) (v : Fin 5) : metacyclicEigenvalue (rem34Slices K 4) k₀ u v =
      (if v.1 = 0 then (4 : ℂ) else -1) + (if u.1 = 0 then 2 else if u.1 = 2 then -2 else 0) := by
    rw [metacyclicEigenvalue_eq, Fin.sum_univ_four]; dsimp only [K, k₀]
    rw [hflt0, sum_fifth_roots_rem34 v, hflt13 1 (Or.inl rfl), hflt2, hflt13 3 (Or.inr rfl)]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul,
      Finset.sum_singleton, Finset.sum_empty, mul_one, add_zero, Fin.val_one, Nat.cast_one]
    rw [show ((3 : Fin 4).1 : ℂ) = (3 : ℂ) by norm_num,
      show ((4 : ℕ) : ℂ) = (4 : ℂ) by norm_num, add_assoc, sum_fourth_roots_rem34 u]
  ext μ; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨u, v, rfl⟩; rw [heval]; fin_cases u <;> fin_cases v <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, 0, by rw [heval]; norm_num⟩, ⟨1, 0, by rw [heval]; norm_num⟩,
      ⟨2, 0, by rw [heval]; norm_num⟩, ⟨0, 1, by rw [heval]; norm_num⟩,
      ⟨1, 1, by rw [heval]; norm_num⟩, ⟨2, 1, by rw [heval]; norm_num⟩]

end Remark34
end Papers.arxiv_2504_04134
end
