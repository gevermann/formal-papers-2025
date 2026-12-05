module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin, Tianlong Ma,
   Weihua Yang, "On the coefficients of interior and exterior polynomials of polymatroids",
   arXiv:2509.22142, https://arxiv.org/abs/2509.22142. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22142.Defs

/-!
# Cut Invariant Properties and Polymatroid Duality for `arxiv-2509.22142`

Formalizes Propositions `\ref{rP+r'P}` and `\ref{P+P*}` and Remark
`\ref{dual-polymatroid,duality-relation}` from Guan–Jin–Ma–Yang (`arXiv:2509.22142`).

## Main declarations

- `eRCut_zero`, `rCut_zero`, `eRPrimeCut_zero`, `rPrimeCut_zero`, `eRCut_mono`,
  `eRCut_le_succ`, `eRCut_le_ncard_of_le`, `rCut_mono_of_le`, `rCut_le_ncard_of_le`,
  `rCut_chain_of_le_r`, `eRPrimeCut_mono`, `eRPrimeCut_le_succ`, `eRPrimeCut_le_ncard_of_le`,
  `rPrimeCut_mono_of_le`, `rPrimeCut_le_ncard_of_le`, `rPrimeCut_chain_of_le_excess`,
  `r_add_one_le_rk_sdiff_add_of_ncard_lt_eRCut`,
  `sum_rk_singleton_add_one_le_rk_add_of_card_lt_eRPrimeCut`: Proposition `\ref{rP+r'P}` (i)–(iii).
- `dual_toBasePolymatroid`, `dual_interiorPoly_eq_exteriorPoly`,
  `dual_exteriorPoly_eq_interiorPoly`: Remark `\ref{dual-polymatroid,duality-relation}` relating
  `P.dual.toBasePolymatroid` to `-P.toBasePolymatroid` and swapping `interiorPoly` and
  `exteriorPoly`.
- `eRPrimeCut_eq_eRCut_dual`, `rPrimeCut_eq_rCut_dual_of_le`,
  `eRCut_eq_eRPrimeCut_dual_of_forall_rk_sdiff`,
  `rCut_eq_rPrimeCut_dual_of_forall_rk_sdiff_of_le`,
  `mem_circuitsOfCard_iff_sdiff_mem_hyperplanesOfCorank_dual`,
  `isCircuit_iff_sdiff_mem_hyperplanesOfCorank_dual`,
  `card_circuitsOfCard_eq_card_hyperplanesOfCorank_dual`: Proposition `\ref{P+P*}` (i)–(ii).

## Source correspondence

In `The_coefficients_of_interior_and_exterior_polynomials.tex`:
- Remark `\ref{dual-polymatroid,duality-relation}` (`L186–195`),
- Proposition `\ref{rP+r'P}` (`L255–262`),
- Proposition `\ref{P+P*}` (`L281–287`).

## Formalization Notes

In Proposition `\ref{P+P*}`(i) (`L284`), the second equality `r_k(P) = r'_k(P^*)` requires
colooplessness `∀ i ∈ P.E, P.rk (P.E \ {i}) = P.r` (since otherwise `P^*.rk {i} < P.rk {i}`);
we formalize both the unconditional first equality `eRPrimeCut P k = eRCut P.dual k` and the
colooplessness-guarded second equality `eRCut_eq_eRPrimeCut_dual_of_forall_rk_sdiff`.
-/

public section

open Set
open scoped Finset

namespace Papers.arxiv_2509_22142

section CutProperties
variable {α : Type*}

/-- `eRCut P 0 = 0` for every polymatroid `P` (Proposition `\ref{rP+r'P}`(ii)). -/
@[simp] theorem eRCut_zero (P : Polymatroid α) : eRCut P 0 = 0 :=
  le_antisymm (eRCut_le_iff.mpr ⟨P.E, Subset.rfl, by simp, by simp⟩) zero_le

/-- `rCut P 0 = 0` for every polymatroid `P` (Proposition `\ref{rP+r'P}`(ii)). -/
@[simp] theorem rCut_zero (P : Polymatroid α) : rCut P 0 = 0 :=
  Nat.cast_inj (R := ℕ∞).mp (by rw [coe_rCut_of_le (Nat.zero_le _), eRCut_zero, Nat.cast_zero])

/-- `eRPrimeCut P 0 = 0` for every polymatroid `P` (Proposition `\ref{rP+r'P}`(ii)). -/
@[simp] theorem eRPrimeCut_zero (P : Polymatroid α) : eRPrimeCut P 0 = 0 :=
  le_antisymm (eRPrimeCut_le_iff.mpr ⟨∅, by simp, by simp, by simp⟩) zero_le

/-- `rPrimeCut P 0 = 0` for every polymatroid `P` (Proposition `\ref{rP+r'P}`(ii)). -/
@[simp] theorem rPrimeCut_zero (P : Polymatroid α) : rPrimeCut P 0 = 0 :=
  Nat.cast_inj (R := ℕ∞).mp
    (by rw [coe_rPrimeCut_of_le (Nat.zero_le _), eRPrimeCut_zero, Nat.cast_zero])

/-- Monotonicity of `eRCut P` in `k` (Proposition `\ref{rP+r'P}`(ii)). -/
theorem eRCut_mono (P : Polymatroid α) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    eRCut P k₁ ≤ eRCut P k₂ := by
  rcases eq_or_ne (eRCut P k₂) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  · have hk₂ : k₂ ≤ P.r := eRCut_ne_top_iff.mp hfin
    rw [← coe_rCut_of_le hk₂]
    obtain ⟨F, hFE, hrk, hle⟩ := eRCut_le_iff.mp (coe_rCut_of_le hk₂).symm.le
    exact eRCut_le_iff.mpr ⟨F, hFE, by omega, hle⟩

/-- Step monotonicity `eRCut P k ≤ eRCut P (k + 1)` (Proposition `\ref{rP+r'P}`(ii)). -/
theorem eRCut_le_succ (P : Polymatroid α) (k : ℕ) : eRCut P k ≤ eRCut P (k + 1) :=
  eRCut_mono P (Nat.le_succ k)

/-- Upper bound `eRCut P k ≤ P.E.ncard` when `k ≤ P.r` (Proposition `\ref{rP+r'P}`(ii)). -/
theorem eRCut_le_ncard_of_le (P : Polymatroid α) {k : ℕ} (hk : k ≤ P.r) :
    eRCut P k ≤ (P.E.ncard : ℕ∞) :=
  eRCut_le_iff.mpr ⟨∅, empty_subset _, by simp [hk], by simp⟩

/-- Monotonicity of `rCut P` on `k₁ ≤ k₂ ≤ P.r` (Proposition `\ref{rP+r'P}`(ii)). -/
theorem rCut_mono_of_le (P : Polymatroid α) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ P.r) :
    rCut P k₁ ≤ rCut P k₂ := by
  rw [← Nat.cast_le (α := ℕ∞), coe_rCut_of_le (hk.trans hk₂), coe_rCut_of_le hk₂]
  exact eRCut_mono P hk

/-- Upper bound `rCut P k ≤ P.E.ncard` when `k ≤ P.r` (Proposition `\ref{rP+r'P}`(ii)). -/
theorem rCut_le_ncard_of_le (P : Polymatroid α) {k : ℕ} (hk : k ≤ P.r) :
    rCut P k ≤ P.E.ncard := by
  rw [← Nat.cast_le (α := ℕ∞), coe_rCut_of_le hk]
  exact eRCut_le_ncard_of_le P hk

/-- Full chain `0 = rCut P 0 ≤ rCut P k ≤ rCut P (k + 1) ≤ P.E.ncard` when `k + 1 ≤ P.r`
(Proposition `\ref{rP+r'P}`(ii)). -/
theorem rCut_chain_of_le_r (P : Polymatroid α) {k : ℕ} (hk : k + 1 ≤ P.r) :
    0 = rCut P 0 ∧ rCut P 0 ≤ rCut P k ∧ rCut P k ≤ rCut P (k + 1) ∧
      rCut P (k + 1) ≤ P.E.ncard :=
  ⟨(rCut_zero P).symm, rCut_mono_of_le P (Nat.zero_le k) (by omega),
    rCut_mono_of_le P (Nat.le_succ k) hk, rCut_le_ncard_of_le P hk⟩

/-- Monotonicity of `eRPrimeCut P` in `k` (Proposition `\ref{rP+r'P}`(ii)). -/
theorem eRPrimeCut_mono (P : Polymatroid α) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    eRPrimeCut P k₁ ≤ eRPrimeCut P k₂ := by
  rcases eq_or_ne (eRPrimeCut P k₂) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  · have hk₂ : k₂ ≤ excess P := eRPrimeCut_ne_top_iff.mp hfin
    rw [← coe_rPrimeCut_of_le hk₂]
    obtain ⟨F, hFE, hrk, hle⟩ := eRPrimeCut_le_iff.mp (coe_rPrimeCut_of_le hk₂).symm.le
    exact eRPrimeCut_le_iff.mpr ⟨F, hFE, by omega, hle⟩

/-- Step monotonicity `eRPrimeCut P k ≤ eRPrimeCut P (k + 1)` (Proposition `\ref{rP+r'P}`(ii)). -/
theorem eRPrimeCut_le_succ (P : Polymatroid α) (k : ℕ) :
    eRPrimeCut P k ≤ eRPrimeCut P (k + 1) :=
  eRPrimeCut_mono P (Nat.le_succ k)

/-- Upper bound `eRPrimeCut P k ≤ P.E.ncard` when `k ≤ excess P`
(Proposition `\ref{rP+r'P}`(ii)). -/
theorem eRPrimeCut_le_ncard_of_le (P : Polymatroid α) {k : ℕ} (hk : k ≤ excess P) :
    eRPrimeCut P k ≤ (P.E.ncard : ℕ∞) := by
  refine eRPrimeCut_le_iff.mpr ⟨P.finite_ground.toFinset, ?_, ?_, ?_⟩
  · rw [P.finite_ground.coe_toFinset]
  · rw [P.finite_ground.coe_toFinset, ← Polymatroid.r_def]
    have hex := excess_add_r P
    omega
  · rw [Set.ncard_eq_toFinset_card P.E P.finite_ground]

/-- Monotonicity of `rPrimeCut P` on `k₁ ≤ k₂ ≤ excess P` (Proposition `\ref{rP+r'P}`(ii)). -/
theorem rPrimeCut_mono_of_le (P : Polymatroid α) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hk₂ : k₂ ≤ excess P) : rPrimeCut P k₁ ≤ rPrimeCut P k₂ := by
  rw [← Nat.cast_le (α := ℕ∞), coe_rPrimeCut_of_le (hk.trans hk₂), coe_rPrimeCut_of_le hk₂]
  exact eRPrimeCut_mono P hk

/-- Upper bound `rPrimeCut P k ≤ P.E.ncard` when `k ≤ excess P`
(Proposition `\ref{rP+r'P}`(ii)). -/
theorem rPrimeCut_le_ncard_of_le (P : Polymatroid α) {k : ℕ} (hk : k ≤ excess P) :
    rPrimeCut P k ≤ P.E.ncard := by
  rw [← Nat.cast_le (α := ℕ∞), coe_rPrimeCut_of_le hk]
  exact eRPrimeCut_le_ncard_of_le P hk

/-- Full chain `0 = rPrimeCut P 0 ≤ rPrimeCut P k ≤ rPrimeCut P (k + 1) ≤ P.E.ncard` when
`k + 1 ≤ excess P` (Proposition `\ref{rP+r'P}`(ii)). -/
theorem rPrimeCut_chain_of_le_excess (P : Polymatroid α) {k : ℕ} (hk : k + 1 ≤ excess P) :
    0 = rPrimeCut P 0 ∧ rPrimeCut P 0 ≤ rPrimeCut P k ∧ rPrimeCut P k ≤ rPrimeCut P (k + 1) ∧
      rPrimeCut P (k + 1) ≤ P.E.ncard :=
  ⟨(rPrimeCut_zero P).symm, rPrimeCut_mono_of_le P (Nat.zero_le k) (by omega),
    rPrimeCut_mono_of_le P (Nat.le_succ k) hk, rPrimeCut_le_ncard_of_le P hk⟩

/-- Strict complement rank lower bound when `(I.ncard : ℕ∞) < eRCut P k`
(Proposition `\ref{rP+r'P}`(iii)). -/
theorem r_lt_rk_sdiff_add_of_ncard_lt_eRCut {P : Polymatroid α} {k : ℕ} {I : Set α}
    (hIE : I ⊆ P.E) (hlt : (I.ncard : ℕ∞) < eRCut P k) : P.r < P.rk (P.E \ I) + k :=
  lt_eRCut_iff.mp hlt I hIE le_rfl

/-- Subtraction-free complement rank bound `P.r + 1 ≤ P.rk (P.E \ I) + k` when
`(I.ncard : ℕ∞) < eRCut P k` (Proposition `\ref{rP+r'P}`(iii)). -/
theorem r_add_one_le_rk_sdiff_add_of_ncard_lt_eRCut {P : Polymatroid α} {k : ℕ} {I : Set α}
    (hIE : I ⊆ P.E) (hlt : (I.ncard : ℕ∞) < eRCut P k) : P.r + 1 ≤ P.rk (P.E \ I) + k :=
  r_lt_rk_sdiff_add_of_ncard_lt_eRCut hIE hlt

/-- Natural-number guarded form of `r_add_one_le_rk_sdiff_add_of_ncard_lt_eRCut`
(Proposition `\ref{rP+r'P}`(iii)). -/
theorem r_add_one_le_rk_sdiff_add_of_ncard_lt_rCut {P : Polymatroid α} {k : ℕ}
    (hk : k ≤ P.r) {I : Set α} (hIE : I ⊆ P.E) (hlt : I.ncard < rCut P k) :
    P.r + 1 ≤ P.rk (P.E \ I) + k :=
  (lt_rCut_iff hk).mp hlt I hIE le_rfl

/-- Strict singleton-sum inequality when `(I.card : ℕ∞) < eRPrimeCut P k`
(Proposition `\ref{rP+r'P}`(iii)). -/
theorem sum_rk_singleton_lt_rk_add_of_card_lt_eRPrimeCut {P : Polymatroid α} {k : ℕ}
    {I : Finset α} (hIE : (I : Set α) ⊆ P.E) (hlt : (I.card : ℕ∞) < eRPrimeCut P k) :
    ∑ i ∈ I, P.rk {i} < P.rk (I : Set α) + k :=
  lt_eRPrimeCut_iff.mp hlt I hIE le_rfl

/-- Subtraction-free bound `∑ i ∈ I, P.rk {i} + 1 ≤ P.rk (I : Set α) + k` when
`(I.card : ℕ∞) < eRPrimeCut P k` (Proposition `\ref{rP+r'P}`(iii)). -/
theorem sum_rk_singleton_add_one_le_rk_add_of_card_lt_eRPrimeCut {P : Polymatroid α} {k : ℕ}
    {I : Finset α} (hIE : (I : Set α) ⊆ P.E) (hlt : (I.card : ℕ∞) < eRPrimeCut P k) :
    (∑ i ∈ I, P.rk {i}) + 1 ≤ P.rk (I : Set α) + k :=
  sum_rk_singleton_lt_rk_add_of_card_lt_eRPrimeCut hIE hlt

/-- Natural-number guarded form of `sum_rk_singleton_add_one_le_rk_add_of_card_lt_eRPrimeCut`
(Proposition `\ref{rP+r'P}`(iii)). -/
theorem sum_rk_singleton_add_one_le_rk_add_of_card_lt_rPrimeCut {P : Polymatroid α} {k : ℕ}
    (hk : k ≤ excess P) {I : Finset α} (hIE : (I : Set α) ⊆ P.E) (hlt : I.card < rPrimeCut P k) :
    (∑ i ∈ I, P.rk {i}) + 1 ≤ P.rk (I : Set α) + k :=
  (lt_rPrimeCut_iff hk).mp hlt I hIE le_rfl

end CutProperties

section BaseDualityAndPolynomialSwap
variable {α : Type*}

/-- Remark `\ref{dual-polymatroid,duality-relation}` (`L190`): the base polymatroid of the
natural dual `P.dual` equals `-P.toBasePolymatroid` translated by `i ↦ P.rk {i}`. -/
theorem dual_toBasePolymatroid (P : Polymatroid α) :
    P.dual.toBasePolymatroid =
      (-P.toBasePolymatroid).translate (fun i ↦ (P.rk {i} : ℤ)) := by
  classical
  refine BasePolymatroid.ext ?_ fun X hX ↦ ?_
  · ext e
    simp [Polymatroid.dual_ground]
  · have hXE : (X : Set α) ⊆ P.E := by
      intro e he
      have he' := hX (Finset.mem_coe.mp he)
      rwa [Polymatroid.toBasePolymatroid_E, Set.Finite.mem_toFinset, Polymatroid.dual_ground] at he'
    have hXsub : X ⊆ P.toBasePolymatroid.E := fun e he ↦
      P.finite_ground.mem_toFinset.mpr (hXE (Finset.mem_coe.mpr he))
    have hsdiff : ((P.toBasePolymatroid.E \ X : Finset α) : Set α) = P.E \ (X : Set α) := by
      ext e
      simp
    rw [Polymatroid.toBasePolymatroid_rk,
      BasePolymatroid.translate_rk_of_subset _ _ (by simpa using hXsub),
      BasePolymatroid.neg_rk_of_subset _ hXsub, Polymatroid.toBasePolymatroid_rk,
      Polymatroid.toBasePolymatroid_rk, hsdiff, Polymatroid.toBasePolymatroid_E,
      Set.Finite.coe_toFinset, P.rk_ground]
    have hdual := congrArg (Nat.cast : ℕ → ℤ) (P.dual_rk_finset_add_r hXE)
    push_cast at hdual
    omega

/-- Remark `\ref{dual-polymatroid,duality-relation}` (`L192`):
`P.dual.toBasePolymatroid.interiorPoly = P.toBasePolymatroid.exteriorPoly`. -/
theorem dual_interiorPoly_eq_exteriorPoly (P : Polymatroid α) :
    P.dual.toBasePolymatroid.interiorPoly = P.toBasePolymatroid.exteriorPoly := by
  rw [dual_toBasePolymatroid, BasePolymatroid.translate_interiorPoly,
    BasePolymatroid.neg_interiorPoly]

/-- Remark `\ref{dual-polymatroid,duality-relation}` (`L192`):
`P.dual.toBasePolymatroid.exteriorPoly = P.toBasePolymatroid.interiorPoly`. -/
theorem dual_exteriorPoly_eq_interiorPoly (P : Polymatroid α) :
    P.dual.toBasePolymatroid.exteriorPoly = P.toBasePolymatroid.interiorPoly := by
  rw [dual_toBasePolymatroid, BasePolymatroid.translate_exteriorPoly,
    BasePolymatroid.neg_exteriorPoly]

end BaseDualityAndPolynomialSwap

section CutAndCircuitDuality
variable {α : Type*}

private lemma enat_eq_of_natCast_le_iff {x y : ℕ∞} (h : ∀ m : ℕ, (m : ℕ∞) ≤ x ↔ (m : ℕ∞) ≤ y) :
    x = y := by
  cases x with
  | top =>
    cases y with
    | top => rfl
    | coe b =>
      have := (h (b + 1)).mp le_top
      exact absurd (Nat.cast_le.mp this) (by omega)
  | coe a =>
    cases y with
    | top =>
      have := (h (a + 1)).mpr le_top
      exact absurd (Nat.cast_le.mp this) (by omega)
    | coe b =>
      congr 1
      exact le_antisymm (Nat.cast_le.mp ((h a).mp le_rfl)) (Nat.cast_le.mp ((h b).mpr le_rfl))

private lemma dual_rk_sdiff_add_k_le_r_iff (P : Polymatroid α) (k : ℕ)
    {F : Finset α} (hF : F ⊆ P.finite_ground.toFinset) :
    P.dual.rk (P.E \ (F : Set α)) + k ≤ P.dual.r ↔ P.rk (F : Set α) + k ≤ ∑ i ∈ F, P.rk {i} := by
  classical
  have hFE : (F : Set α) ⊆ P.E := fun e he ↦
    P.finite_ground.mem_toFinset.mp (hF (Finset.mem_coe.mp he))
  have hsdiff : P.E \ (P.E \ (F : Set α)) = (F : Set α) := by
    ext e
    simp only [Set.mem_sdiff]
    exact ⟨fun ⟨_, h⟩ ↦ by tauto, fun he ↦ ⟨hFE he, fun h ↦ h.2 he⟩⟩
  have h1 := P.dual_rk_add_r (Set.sdiff_subset : P.E \ (F : Set α) ⊆ P.E)
  rw [hsdiff] at h1
  have hto : (P.finite_ground.subset (Set.sdiff_subset : P.E \ (F : Set α) ⊆ P.E)).toFinset =
      P.finite_ground.toFinset \ F := by
    ext e
    simp
  rw [hto] at h1
  have h2 := P.dual_r_add_r
  have hsum : (∑ i ∈ F, P.rk {i}) + ∑ i ∈ P.finite_ground.toFinset \ F, P.rk {i} =
      ∑ i ∈ P.finite_ground.toFinset, P.rk {i} := by
    rw [add_comm, Finset.sum_sdiff hF]
  omega

/-- Proposition `\ref{P+P*}`(i) (first equality, unconditional): `r'_k(P) = r_k(P^*)`. -/
theorem eRPrimeCut_eq_eRCut_dual (P : Polymatroid α) (k : ℕ) :
    eRPrimeCut P k = eRCut P.dual k := by
  classical
  refine enat_eq_of_natCast_le_iff fun m ↦ ?_
  rw [le_eRPrimeCut_iff, le_eRCut_iff]
  constructor
  · intro h S hSE hrk
    rw [Polymatroid.dual_ground] at hSE ⊢
    have hcomp_fin : (P.E \ S).Finite := P.finite_ground.subset Set.sdiff_subset
    let F := hcomp_fin.toFinset
    have hFsub : F ⊆ P.finite_ground.toFinset := fun e he ↦
      P.finite_ground.mem_toFinset.mpr (hcomp_fin.mem_toFinset.mp he).1
    have hFcoe : (F : Set α) = P.E \ S := hcomp_fin.coe_toFinset
    have hsdiff : P.E \ (F : Set α) = S := by
      rw [hFcoe]
      ext e
      simp only [Set.mem_sdiff]
      exact ⟨fun ⟨_, h⟩ ↦ by tauto, fun he ↦ ⟨hSE he, fun h ↦ h.2 he⟩⟩
    have hrk' : P.rk (F : Set α) + k ≤ ∑ i ∈ F, P.rk {i} :=
      (dual_rk_sdiff_add_k_le_r_iff P k hFsub).mp (hsdiff.symm ▸ hrk)
    have hcard := h F (hFcoe ▸ Set.sdiff_subset) hrk'
    rwa [Set.ncard_eq_toFinset_card (P.E \ S) hcomp_fin]
  · intro h F hFE hrk
    have hFsub : F ⊆ P.finite_ground.toFinset := fun e he ↦
      P.finite_ground.mem_toFinset.mpr (hFE he)
    have hrk' : P.dual.rk (P.E \ (F : Set α)) + k ≤ P.dual.r :=
      (dual_rk_sdiff_add_k_le_r_iff P k hFsub).mpr hrk
    have hcard := h (P.E \ (F : Set α))
      (by rw [Polymatroid.dual_ground]; exact Set.sdiff_subset) hrk'
    rw [Polymatroid.dual_ground] at hcard
    have hsdiff : P.E \ (P.E \ (F : Set α)) = (F : Set α) := by
      ext e
      simp only [Set.mem_sdiff]
      exact ⟨fun ⟨_, h⟩ ↦ by tauto, fun he ↦ ⟨hFE he, fun h ↦ h.2 he⟩⟩
    rwa [hsdiff, Set.ncard_coe_finset] at hcard

/-- Natural-number form of `eRPrimeCut_eq_eRCut_dual` when `k ≤ excess P`
(Proposition `\ref{P+P*}`(i)). -/
theorem rPrimeCut_eq_rCut_dual_of_le (P : Polymatroid α) {k : ℕ} (hk : k ≤ excess P) :
    rPrimeCut P k = rCut P.dual k :=
  Nat.cast_inj (R := ℕ∞).mp (by
    rw [coe_rPrimeCut_of_le hk, coe_rCut_of_le (excess_eq_dual_r P ▸ hk),
      eRPrimeCut_eq_eRCut_dual])

/-- Proposition `\ref{P+P*}`(i) (second equality, guarded by colooplessness): when every
element `i ∈ P.E` satisfies `P.rk (P.E \ {i}) = P.r`, `r_k(P) = r'_k(P^*)`. -/
theorem eRCut_eq_eRPrimeCut_dual_of_forall_rk_sdiff {P : Polymatroid α}
    (hcol : ∀ i ∈ P.E, P.rk (P.E \ {i}) = P.r) (k : ℕ) :
    eRCut P k = eRPrimeCut P.dual k := by
  classical
  have hsing : ∀ i ∈ P.E, P.dual.rk {i} = P.rk {i} := fun i hi ↦ by
    have h := P.dual_rk_singleton_add_r hi
    rw [hcol i hi] at h
    omega
  have hrk_iff : ∀ F : Finset α, F ⊆ P.finite_ground.toFinset →
      (P.dual.rk (F : Set α) + k ≤ ∑ i ∈ F, P.dual.rk {i} ↔
        P.rk (P.E \ (F : Set α)) + k ≤ P.r) := by
    intro F hF
    have hFE : (F : Set α) ⊆ P.E := fun e he ↦
      P.finite_ground.mem_toFinset.mp (hF (Finset.mem_coe.mp he))
    have hsum : ∑ i ∈ F, P.dual.rk {i} = ∑ i ∈ F, P.rk {i} :=
      Finset.sum_congr rfl fun i hi ↦ hsing i (hFE (Finset.mem_coe.mpr hi))
    have h1 := P.dual_rk_finset_add_r hFE
    rw [hsum]
    omega
  refine enat_eq_of_natCast_le_iff fun m ↦ ?_
  rw [le_eRCut_iff, le_eRPrimeCut_iff]
  constructor
  · intro h F hFE hrk
    rw [Polymatroid.dual_ground] at hFE
    have hFsub : F ⊆ P.finite_ground.toFinset := fun e he ↦
      P.finite_ground.mem_toFinset.mpr (hFE he)
    have hrk' := (hrk_iff F hFsub).mp hrk
    have hcard := h (P.E \ (F : Set α)) Set.sdiff_subset hrk'
    have hsdiff : P.E \ (P.E \ (F : Set α)) = (F : Set α) := by
      ext e
      simp only [Set.mem_sdiff]
      exact ⟨fun ⟨_, h⟩ ↦ by tauto, fun he ↦ ⟨hFE he, fun h ↦ h.2 he⟩⟩
    rwa [hsdiff, Set.ncard_coe_finset] at hcard
  · intro h S hSE hrk
    have hcomp_fin : (P.E \ S).Finite := P.finite_ground.subset Set.sdiff_subset
    let F := hcomp_fin.toFinset
    have hFsub : F ⊆ P.finite_ground.toFinset := fun e he ↦
      P.finite_ground.mem_toFinset.mpr (hcomp_fin.mem_toFinset.mp he).1
    have hFcoe : (F : Set α) = P.E \ S := hcomp_fin.coe_toFinset
    have hsdiff : P.E \ (F : Set α) = S := by
      rw [hFcoe]
      ext e
      simp only [Set.mem_sdiff]
      exact ⟨fun ⟨_, h⟩ ↦ by tauto, fun he ↦ ⟨hSE he, fun h ↦ h.2 he⟩⟩
    have hrk' := (hrk_iff F hFsub).mpr (hsdiff.symm ▸ hrk)
    have hcard := h F (by rw [Polymatroid.dual_ground, hFcoe]; exact Set.sdiff_subset) hrk'
    rwa [Set.ncard_eq_toFinset_card (P.E \ S) hcomp_fin]

/-- Natural-number form of `eRCut_eq_eRPrimeCut_dual_of_forall_rk_sdiff` when `k ≤ P.r`
(Proposition `\ref{P+P*}`(i)). -/
theorem rCut_eq_rPrimeCut_dual_of_forall_rk_sdiff_of_le {P : Polymatroid α}
    (hcol : ∀ i ∈ P.E, P.rk (P.E \ {i}) = P.r) {k : ℕ} (hk : k ≤ P.r) :
    rCut P k = rPrimeCut P.dual k := by
  have heq := eRCut_eq_eRPrimeCut_dual_of_forall_rk_sdiff hcol k
  have hk' : k ≤ excess P.dual :=
    eRPrimeCut_ne_top_iff.mp (heq ▸ eRCut_ne_top_iff.mpr hk)
  exact Nat.cast_inj (R := ℕ∞).mp (by rw [coe_rCut_of_le hk, coe_rPrimeCut_of_le hk', heq])

/-- Complement equivalence between polymatroid circuits of `P` and hyperplanes of `P.dual`
(Proposition `\ref{P+P*}`(ii)): for `C ⊆ P.finite_ground.toFinset`, `C ∈ circuitsOfCard P j` if
and only if `P.finite_ground.toFinset \ C ∈ hyperplanesOfCorank P.dual j`. -/
theorem mem_circuitsOfCard_iff_sdiff_mem_hyperplanesOfCorank_dual [DecidableEq α]
    {P : Polymatroid α} {j : ℕ} {C : Finset α} (hC : C ⊆ P.finite_ground.toFinset) :
    C ∈ circuitsOfCard P j ↔ P.finite_ground.toFinset \ C ∈ hyperplanesOfCorank P.dual j := by
  let H := P.finite_ground.toFinset \ C
  have hCE : (C : Set α) ⊆ P.E := fun e he ↦
    P.finite_ground.mem_toFinset.mp (hC (Finset.mem_coe.mp he))
  have hHE : (H : Set α) ⊆ P.dual.E := by
    rw [Polymatroid.dual_ground]
    intro e he
    exact P.finite_ground.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp he)).1
  have hHcoe : (H : Set α) = P.E \ (C : Set α) := by
    ext e
    simp [H]
  have hsdiffH : P.E \ (H : Set α) = (C : Set α) := by
    rw [hHcoe]
    ext e
    simp only [Set.mem_sdiff]
    exact ⟨fun ⟨_, h⟩ ↦ by tauto, fun he ↦ ⟨hCE he, fun h ↦ h.2 he⟩⟩
  have h1 := P.dual_rk_finset_add_r (S := H) (by rwa [Polymatroid.dual_ground] at hHE)
  rw [hsdiffH] at h1
  have h2 := P.dual_r_add_r
  have hsum : (∑ i ∈ C, P.rk {i}) + ∑ i ∈ H, P.rk {i} =
      ∑ i ∈ P.finite_ground.toFinset, P.rk {i} := by
    rw [add_comm, Finset.sum_sdiff hC]
  have hrk_iff : P.rk (C : Set α) + 1 = ∑ i ∈ C, P.rk {i} ↔
      P.dual.rk (H : Set α) + 1 = P.dual.r := by omega
  have hto : P.dual.finite_ground.toFinset = P.finite_ground.toFinset := by
    ext e
    simp [Polymatroid.dual_ground]
  have hss : P.dual.finite_ground.toFinset \ H = C := by
    rw [hto]
    exact Finset.sdiff_sdiff_eq_self hC
  have hstep : P.dual.rk (H : Set α) + 1 = P.dual.r → ∀ e ∈ C,
      (P.rk ((C.erase e : Finset α) : Set α) = ∑ i ∈ C.erase e, P.rk {i}) ↔
        P.dual.rk (H : Set α) < P.dual.rk (insert e (H : Set α)) := by
    intro hrkH e heC
    have hinsH : ((insert e H : Finset α) : Set α) = P.E \ ((C.erase e : Finset α) : Set α) := by
      ext x
      simp only [Finset.coe_insert, hHcoe, Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe,
        Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨hxE, hxC⟩)
        · exact ⟨hCE (Finset.mem_coe.mpr heC), fun h ↦ h.1 rfl⟩
        · exact ⟨hxE, fun h ↦ hxC h.2⟩
      · rintro ⟨hxE, hx⟩
        by_cases hxe : x = e
        · exact Or.inl hxe
        · exact Or.inr ⟨hxE, fun hxC ↦ hx ⟨hxe, hxC⟩⟩
    have hins_sub : ((insert e H : Finset α) : Set α) ⊆ P.E := by
      rw [hinsH]; exact Set.sdiff_subset
    have h3 := P.dual_rk_finset_add_r hins_sub
    have hcer_sub : ((C.erase e : Finset α) : Set α) ⊆ P.E := fun x hx ↦
      hCE (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hx)))
    rw [hinsH, Set.sdiff_sdiff_cancel_left hcer_sub] at h3
    have hsum_er : (∑ i ∈ C.erase e, P.rk {i}) + ∑ i ∈ insert e H, P.rk {i} =
        ∑ i ∈ P.finite_ground.toFinset, P.rk {i} := by
      have heq : insert e H = P.finite_ground.toFinset \ C.erase e := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, H]
        refine ⟨?_, ?_⟩
        · rintro (rfl | ⟨hxE, hxC⟩)
          · exact ⟨hC heC, fun h ↦ h.1 rfl⟩
          · exact ⟨hxE, fun h ↦ hxC h.2⟩
        · rintro ⟨hxE, hx⟩
          by_cases hxe : x = e
          · exact Or.inl hxe
          · exact Or.inr ⟨hxE, fun hxC ↦ hx ⟨hxe, hxC⟩⟩
      rw [heq, add_comm, Finset.sum_sdiff ((Finset.erase_subset _ _).trans hC)]
    have hle := P.dual.rk_le_r (P.E \ ((C.erase e : Finset α) : Set α))
    rw [← Finset.coe_insert, hinsH]
    omega
  rw [mem_circuitsOfCard_iff, isCircuit_finset_iff, mem_hyperplanesOfCorank_iff_sdiff_card]
  rw [hss]
  constructor
  · rintro ⟨⟨_, hrkC, hminC⟩, hCj⟩
    have hrkH := hrk_iff.mp hrkC
    refine ⟨hHE, isFlat_iff_forall.mpr ⟨hHE, fun e he ↦ ?_⟩, hrkH, hCj⟩
    rw [Polymatroid.dual_ground, hHcoe] at he
    have heC : e ∈ C := Finset.mem_coe.mp (by
      by_contra hnot
      exact he.2 ⟨he.1, hnot⟩)
    exact (hstep hrkH e heC).mp (hminC e heC)
  · rintro ⟨_, hflatH, hrkH, hCj⟩
    have hrkC := hrk_iff.mpr hrkH
    refine ⟨⟨hCE, hrkC, fun e heC ↦ ?_⟩, hCj⟩
    have heH : e ∈ P.dual.E \ (H : Set α) := by
      rw [Polymatroid.dual_ground, hHcoe]
      exact ⟨hCE (Finset.mem_coe.mpr heC), fun h ↦ h.2 (Finset.mem_coe.mpr heC)⟩
    exact (hstep hrkH e heC).mpr ((isFlat_iff_forall.mp hflatH).2 e heH)

/-- Predicate form of `mem_circuitsOfCard_iff_sdiff_mem_hyperplanesOfCorank_dual`: for
`C ⊆ P.finite_ground.toFinset`, `IsCircuit P (C : Set α)` holds iff
`P.finite_ground.toFinset \ C ∈ hyperplanesOfCorank P.dual C.card`. -/
theorem isCircuit_iff_sdiff_mem_hyperplanesOfCorank_dual [DecidableEq α]
    {P : Polymatroid α} {C : Finset α} (hC : C ⊆ P.finite_ground.toFinset) :
    IsCircuit P (C : Set α) ↔
      P.finite_ground.toFinset \ C ∈ hyperplanesOfCorank P.dual C.card := by
  rw [← mem_circuitsOfCard_iff_sdiff_mem_hyperplanesOfCorank_dual hC, mem_circuitsOfCard_iff,
    and_iff_left rfl]

/-- Proposition `\ref{P+P*}`(ii): `|C_j(P)| = |H_j(P^*)|` for all `j : ℕ`. -/
theorem card_circuitsOfCard_eq_card_hyperplanesOfCorank_dual (P : Polymatroid α) (j : ℕ) :
    (circuitsOfCard P j).card = (hyperplanesOfCorank P.dual j).card := by
  classical
  refine Finset.card_bij (fun C _ ↦ P.finite_ground.toFinset \ C)
    (fun C hC ↦ ?_) (fun C₁ hC₁ C₂ hC₂ h ↦ ?_) (fun H hH ↦ ?_)
  · have hCsub : C ⊆ P.finite_ground.toFinset := by
      have hCE := (isCircuit_def P (C : Set α)).mp (mem_circuitsOfCard_iff.mp hC).1
      exact fun e he ↦ P.finite_ground.mem_toFinset.mpr (hCE.1 (Finset.mem_coe.mpr he))
    exact (mem_circuitsOfCard_iff_sdiff_mem_hyperplanesOfCorank_dual hCsub).mp hC
  · have hC₁sub : C₁ ⊆ P.finite_ground.toFinset := by
      have hCE := (isCircuit_def P (C₁ : Set α)).mp (mem_circuitsOfCard_iff.mp hC₁).1
      exact fun e he ↦ P.finite_ground.mem_toFinset.mpr (hCE.1 (Finset.mem_coe.mpr he))
    have hC₂sub : C₂ ⊆ P.finite_ground.toFinset := by
      have hCE := (isCircuit_def P (C₂ : Set α)).mp (mem_circuitsOfCard_iff.mp hC₂).1
      exact fun e he ↦ P.finite_ground.mem_toFinset.mpr (hCE.1 (Finset.mem_coe.mpr he))
    rw [← Finset.sdiff_sdiff_eq_self hC₁sub, ← Finset.sdiff_sdiff_eq_self hC₂sub, h]
  · have hHsub : H ⊆ P.finite_ground.toFinset := by
      have hHE := (mem_hyperplanesOfCorank_iff.mp hH).1
      rw [Polymatroid.dual_ground] at hHE
      exact fun e he ↦ P.finite_ground.mem_toFinset.mpr (hHE (Finset.mem_coe.mpr he))
    refine ⟨P.finite_ground.toFinset \ H, ?_, Finset.sdiff_sdiff_eq_self hHsub⟩
    exact (mem_circuitsOfCard_iff_sdiff_mem_hyperplanesOfCorank_dual Finset.sdiff_subset).mpr
      (by rwa [Finset.sdiff_sdiff_eq_self hHsub])

end CutAndCircuitDuality

section HyperplaneComplementLemmas
variable {α : Type*}

private lemma sdiff_insert_eq (A B : Set α) (t : α) : A \ insert t B = (A \ {t}) \ B := by
  ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma insert_sdiff_insert_eq {A B : Set α} {t : α} (htA : t ∈ A) (htB : t ∉ B) :
    insert t (A \ insert t B) = A \ B := by
  classical
  ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff]
  exact ⟨fun h ↦ h.elim (fun hxt ↦ ⟨hxt ▸ htA, hxt ▸ htB⟩)
      (fun ⟨hxA, hx⟩ ↦ ⟨hxA, fun h ↦ hx (Or.inr h)⟩),
    fun ⟨hxA, hxB⟩ ↦ if hxt : x = t then Or.inl hxt else Or.inr ⟨hxA, fun h ↦ h.elim hxt hxB⟩⟩

private lemma sdiff_erase_eq_insert [DecidableEq α] {A : Set α} {I : Finset α} {e : α}
    (heA : e ∈ A) : A \ ((I.erase e : Finset α) : Set α) = insert e (A \ (I : Set α)) := by
  ext x; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_erase, Set.mem_insert_iff]
  exact ⟨fun ⟨hxA, hx⟩ ↦ if hxe : x = e then Or.inl hxe else Or.inr ⟨hxA, fun h ↦ hx ⟨hxe, h⟩⟩,
    fun h ↦ h.elim (fun hxe ↦ ⟨hxe ▸ heA, fun h ↦ h.1 hxe⟩)
      (fun ⟨hxA, hxI⟩ ↦ ⟨hxA, fun h ↦ hxI h.2⟩)⟩

private lemma sdiff_insert_erase_eq [DecidableEq α] {A : Set α} {I : Finset α} {t e : α}
    (heA : e ∈ A) (het : e ≠ t) :
    A \ insert t ((I.erase e : Finset α) : Set α) = insert e (A \ insert t (I : Set α)) := by
  rw [sdiff_insert_eq, sdiff_insert_eq, sdiff_erase_eq_insert (show e ∈ A \ {t} from ⟨heA, het⟩)]

private lemma insert_sdiff_erase_complement [DecidableEq α] {E H : Finset α} {t : α}
    (htE : t ∈ E) (hH : H ⊆ E.erase t) : insert t H = E \ (E.erase t \ H) := by
  ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
  exact ⟨fun h ↦ h.elim (fun hxt ↦ ⟨hxt ▸ htE, fun h ↦ h.1.1 hxt⟩)
      (fun hxH ↦ ⟨(Finset.mem_erase.mp (hH hxH)).2, fun h ↦ h.2 hxH⟩),
    fun ⟨hxE, hx⟩ ↦ if hxt : x = t then Or.inl hxt
      else Or.inr (by by_contra hxH; exact hx ⟨⟨hxt, hxE⟩, hxH⟩)⟩

private lemma erase_sdiff_complement_eq_erase [DecidableEq α] {E H : Finset α} {t : α}
    (hH : H ⊆ E) : E.erase t \ (E \ H) = H.erase t := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
  exact ⟨fun ⟨⟨hxt, hxE⟩, hx⟩ ↦ ⟨hxt, by by_contra hxH; exact hx ⟨hxE, hxH⟩⟩,
    fun ⟨hxt, hxH⟩ ↦ ⟨⟨hxt, hH hxH⟩, fun h ↦ h.2 hxH⟩⟩

/-- Complement characterization of `R.finite_ground.toFinset \ I ∈ hyperplanesOfCorank R q`. -/
theorem mem_hyperplanesOfCorank_iff_sdiff [DecidableEq α] {R : Polymatroid α} {q : ℕ}
    {I : Finset α} (hI : I ⊆ R.finite_ground.toFinset) :
    R.finite_ground.toFinset \ I ∈ hyperplanesOfCorank R q ↔ R.rk (R.E \ (I : Set α)) + 1 = R.r ∧
      (∀ e ∈ I, R.rk (R.E \ (I : Set α)) < R.rk (R.E \ ((I.erase e : Finset α) : Set α))) ∧
      I.card = q := by
  have hcard : (R.finite_ground.toFinset \ I).card + q = R.finite_ground.toFinset.card ↔
      I.card = q := by have := Finset.card_sdiff_add_card_eq_card hI; omega
  rw [mem_hyperplanesOfCorank_iff, show ((R.finite_ground.toFinset \ I : Finset α) : Set α) =
    R.E \ (I : Set α) by ext x; simp, isFlat_iff_forall, hcard]
  refine ⟨fun ⟨_, ⟨_, hflat⟩, hrk, hq⟩ ↦ ⟨hrk, fun e heI ↦ ?_, hq⟩,
    fun ⟨hrk, hflat, hq⟩ ↦ ⟨Set.sdiff_subset, ⟨Set.sdiff_subset, fun e he ↦ ?_⟩, hrk, hq⟩⟩
  · have heE := R.finite_ground.mem_toFinset.mp (hI heI)
    have hlt := hflat e ⟨heE, fun h ↦ h.2 (Finset.mem_coe.mpr heI)⟩; rwa [sdiff_erase_eq_insert heE]
  · have heI : e ∈ I := Finset.mem_coe.mp (by by_contra hnot; exact he.2 ⟨he.1, hnot⟩)
    have hlt := hflat e heI; rwa [sdiff_erase_eq_insert he.1] at hlt

/-- Complement characterization of hyperplanes of a minor/slice `Q` on `P.E \ {t}`. -/
theorem hyperplane_minor_sdiff_iff [DecidableEq α] {P Q : Polymatroid α} {t : α}
    (hQE : Q.E = P.E \ {t}) {q : ℕ} {I : Finset α} (hI : I ⊆ P.finite_ground.toFinset.erase t) :
    Q.finite_ground.toFinset \ I ∈ hyperplanesOfCorank Q q ↔
      Q.rk (P.E \ insert t (I : Set α)) + 1 = Q.r ∧
        (∀ e ∈ I, Q.rk (P.E \ insert t (I : Set α)) <
          Q.rk (P.E \ insert t ((I.erase e : Finset α) : Set α))) ∧ I.card = q := by
  have htoQ : Q.finite_ground.toFinset = P.finite_ground.toFinset.erase t := by
    ext e; simp [hQE, and_comm]
  rw [mem_hyperplanesOfCorank_iff_sdiff (htoQ ▸ hI), hQE, ← sdiff_insert_eq]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun e _ ↦ by
    rw [← sdiff_insert_eq]

/-- Cut monotonicity under singleton contraction `P.contract {t}`. -/
theorem lt_eRCut_contract_singleton {P : Polymatroid α} {t : α} (ht : t ∈ P.E) {i : ℕ}
    (hlt : (i : ℕ∞) < eRCut P 2) : (i : ℕ∞) < eRCut (P.contract {t}) 2 := by
  rw [lt_eRCut_iff] at hlt ⊢; intro I hIE hIcard; rw [Polymatroid.contract_ground] at hIE
  have hu : ((P.contract {t}).E \ I) ∪ {t} = P.E \ I := by
    rw [Polymatroid.contract_ground, ← sdiff_insert_eq, Set.union_singleton]
    exact insert_sdiff_insert_eq ht fun h ↦ (hIE h).2 rfl
  have hcon_r : (P.contract {t}).r + P.rk {t} = P.r := by
    rw [Polymatroid.r_def, Polymatroid.contract_ground, Polymatroid.contract_rk,
      Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr ht), P.rk_ground]
    have := P.rk_ground ▸ P.rk_mono (Set.singleton_subset_iff.mpr ht); omega
  have := hlt I (hIE.trans Set.sdiff_subset) hIcard; rw [Polymatroid.contract_rk, hu]; omega

/-- Cut decrement bound under slice polymatroid `eraseSlicePolymatroid P ht hj` (`j < P.rk {t}`). -/
theorem lt_eRCut_eraseSlicePolymatroid {P : Polymatroid α} {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ polyCoordRange P t) (hjlt : j < (P.rk {t} : ℤ)) {m : ℕ}
    (hlt : ((m + 1 : ℕ) : ℕ∞) < eRCut P 2) :
    (m : ℕ∞) < eRCut (eraseSlicePolymatroid P ht hj) 2 := by
  have hj0 : 0 ≤ j := nonneg_of_mem_polyCoordRange hj
  have hkle : j.toNat ≤ P.r := by
    have := P.rk_ground ▸ P.rk_mono (Set.singleton_subset_iff.mpr ht); omega
  rw [lt_eRCut_iff] at hlt ⊢; intro I hIE hIcard; rw [eraseSlicePolymatroid_ground] at hIE
  have htI : t ∉ I := fun h ↦ (hIE h).2 rfl
  have hIfin := (P.finite_ground.subset Set.sdiff_subset).subset hIE
  rw [eraseSlicePolymatroid_ground, ← sdiff_insert_eq,
    eraseSlicePolymatroid_rk_of_subset P ht hj (by rw [sdiff_insert_eq]; exact Set.sdiff_subset),
    insert_sdiff_insert_eq ht htI, eraseSlicePolymatroid_r P ht hj]
  have h1 := hlt (insert t I) (Set.insert_subset ht (hIE.trans Set.sdiff_subset))
    (by rw [Set.ncard_insert_of_notMem htI hIfin]; omega)
  have h2 := hlt I (hIE.trans Set.sdiff_subset) (by omega)
  omega

/-- Single-element erase characterization of corank-1 hyperplanes. -/
theorem erase_mem_hyperplanesOfCorank_one_iff [DecidableEq α] {P : Polymatroid α}
    {x : α} (hx : x ∈ P.finite_ground.toFinset) :
    P.finite_ground.toFinset.erase x ∈ hyperplanesOfCorank P 1 ↔ P.rk (P.E \ {x}) + 1 = P.r := by
  have hxE : x ∈ P.E := P.finite_ground.mem_toFinset.mp hx
  rw [mem_hyperplanesOfCorank_iff, show ((P.finite_ground.toFinset.erase x : Finset α) : Set α) =
    P.E \ {x} by ext e; simp]
  refine ⟨fun h ↦ h.2.2.1, fun hrk ↦ ⟨Set.sdiff_subset,
    isFlat_iff_forall.mpr ⟨Set.sdiff_subset, fun e he ↦ ?_⟩, hrk, ?_⟩⟩
  · have hex : e = x := by by_contra hne; exact he.2 ⟨he.1, hne⟩
    subst hex; rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hxE, P.rk_ground]; omega
  · rw [Finset.card_erase_of_mem hx]; have := Finset.card_pos.mpr ⟨x, hx⟩; omega

/-- Every corank-1 hyperplane has the form `E.erase x` with `P.rk (P.E \ {x}) + 1 = P.r`. -/
theorem hyperplane_one_eq_erase [DecidableEq α] {P : Polymatroid α} {H : Finset α}
    (hH : H ∈ hyperplanesOfCorank P 1) : ∃ x ∈ P.finite_ground.toFinset,
      H = P.finite_ground.toFinset.erase x ∧ P.rk (P.E \ {x}) + 1 = P.r := by
  have hHsub : H ⊆ P.finite_ground.toFinset := fun e he ↦
    P.finite_ground.mem_toFinset.mpr ((mem_hyperplanesOfCorank_iff.mp hH).1 he)
  have hcard := (mem_hyperplanesOfCorank_iff.mp hH).2.2.2
  have hpos : 0 < (P.finite_ground.toFinset \ H).card := by
    have := Finset.card_sdiff_add_card_eq_card hHsub; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hxE : x ∈ P.finite_ground.toFinset := (Finset.mem_sdiff.mp hx).1
  have hHeq : H = P.finite_ground.toFinset.erase x := Finset.eq_of_subset_of_card_le
    (Finset.subset_erase.mpr ⟨hHsub, (Finset.mem_sdiff.mp hx).2⟩)
    (by rw [Finset.card_erase_of_mem hxE]; omega)
  exact ⟨x, hxE, hHeq, (erase_mem_hyperplanesOfCorank_one_iff hxE).mp (hHeq ▸ hH)⟩

/-- When `(1 : ℕ∞) < eRCut P 2`, `|H_1(P)| = ∑_{i ∈ E} (P.r - P.rk (P.E \ {i}))`. -/
theorem card_hyperplanesOfCorank_one_eq_sum (P : Polymatroid α) (hlt : (1 : ℕ∞) < eRCut P 2) :
    ((hyperplanesOfCorank P 1).card : ℤ) =
      ∑ i ∈ P.finite_ground.toFinset, ((P.r - P.rk (P.E \ {i}) : ℕ) : ℤ) := by
  classical
  let E := P.finite_ground.toFinset; let F := E.filter (fun x ↦ P.rk (P.E \ {x}) + 1 = P.r)
  have hbij : (hyperplanesOfCorank P 1).card = F.card :=
    (Finset.card_bij (fun x _ ↦ E.erase x)
      (fun x hx ↦ (erase_mem_hyperplanesOfCorank_one_iff (Finset.mem_filter.mp hx).1).mpr
        (Finset.mem_filter.mp hx).2)
      (fun x₁ hx₁ x₂ _ h ↦ by
        by_contra hne
        exact Finset.notMem_erase x₁ E
          (h ▸ Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hx₁).1⟩))
      (fun H hH ↦ by
        obtain ⟨x, hxE, rfl, hrk⟩ := hyperplane_one_eq_erase hH
        exact ⟨x, Finset.mem_filter.mpr ⟨hxE, hrk⟩, rfl⟩)).symm
  have hsum : ∑ i ∈ E, (P.r - P.rk (P.E \ {i})) = F.card := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h1 := r_add_one_le_rk_sdiff_add_of_ncard_lt_eRCut
      (Set.singleton_subset_iff.mpr (P.finite_ground.mem_toFinset.mp hi)) (by simpa using hlt)
    have h2 : P.rk (P.E \ {i}) ≤ P.r := P.rk_ground ▸ P.rk_mono Set.sdiff_subset
    split_ifs <;> omega
  rw [hbij, ← hsum, Nat.cast_sum]

/-- Bijection between `H_q(Q)` and `H_q(P) \ H^t_q(P)` under a uniform rank shift by `k`. -/
theorem card_hyperplanesOfCorank_eq_card_sdiff_avoiding_of_rank_shift [DecidableEq α]
    {P Q : Polymatroid α} {t : α} (ht : t ∈ P.E) (k q : ℕ) (hQE : Q.E = P.E \ {t})
    (hQr : Q.r + k = P.r)
    (hrk_shift : ∀ I : Finset α, I ⊆ P.finite_ground.toFinset.erase t → I.card ≤ q →
      Q.rk (P.E \ insert t (I : Set α)) + k = P.rk (P.E \ (I : Set α))) :
    (hyperplanesOfCorank Q q).card =
      (hyperplanesOfCorank P q \ avoidingHyperplanes P t q).card := by
  let E := P.finite_ground.toFinset
  have htoQ : Q.finite_ground.toFinset = E.erase t := by ext e; simp [E, hQE, and_comm]
  have hmem_iff : ∀ I : Finset α, I ⊆ E.erase t →
      (Q.finite_ground.toFinset \ I ∈ hyperplanesOfCorank Q q ↔ E \ I ∈ hyperplanesOfCorank P q) :=
    fun I hI ↦ by
      have hIP : I ⊆ E := hI.trans (Finset.erase_subset _ _)
      rw [hyperplane_minor_sdiff_iff hQE hI, mem_hyperplanesOfCorank_iff_sdiff hIP]
      have hflat : I.card = q →
          ((∀ e ∈ I, Q.rk (P.E \ insert t (I : Set α)) <
              Q.rk (P.E \ insert t ((I.erase e : Finset α) : Set α))) ↔
            (∀ e ∈ I, P.rk (P.E \ (I : Set α)) <
              P.rk (P.E \ ((I.erase e : Finset α) : Set α)))) := fun hqI ↦
        forall₂_congr fun e heI ↦ by
          have heE := P.finite_ground.mem_toFinset.mp (hIP heI)
          have het : e ≠ t := (Finset.mem_erase.mp (hI heI)).1
          have h1 := hrk_shift I hI (by omega)
          have h2 := hrk_shift (I.erase e) ((Finset.erase_subset _ _).trans hI)
            (Finset.card_erase_le.trans (by omega))
          rw [sdiff_insert_erase_eq heE het, sdiff_erase_eq_insert heE] at h2 ⊢; omega
      exact ⟨fun ⟨hrQ, hfQ, hqI⟩ ↦ ⟨by have := hrk_shift I hI (by omega); omega,
          (hflat hqI).mp hfQ, hqI⟩,
        fun ⟨hrP, hfP, hqI⟩ ↦ ⟨by have := hrk_shift I hI (by omega); omega,
          (hflat hqI).mpr hfP, hqI⟩⟩
  refine Finset.card_bij (fun H _ ↦ insert t H) (fun H hH ↦ ?_)
    (fun H₁ hH₁ H₂ hH₂ h ↦ ?_) (fun H' hH' ↦ ?_)
  · have hHE : (H : Set α) ⊆ P.E \ {t} := hQE ▸ (mem_hyperplanesOfCorank_iff.mp hH).1
    have hHsub : H ⊆ E.erase t := fun x hx ↦
      Finset.mem_erase.mpr ⟨(hHE hx).2, P.finite_ground.mem_toFinset.mpr (hHE hx).1⟩
    have hinsH := insert_sdiff_erase_complement (P.finite_ground.mem_toFinset.mpr ht) hHsub
    rw [Finset.mem_sdiff, mem_avoidingHyperplanes_iff, hinsH]
    refine ⟨(hmem_iff (E.erase t \ H) Finset.sdiff_subset).mp ?_,
      fun hnot ↦ hnot.2 (hinsH ▸ Finset.mem_insert_self t H)⟩
    rwa [htoQ, Finset.sdiff_sdiff_eq_self hHsub]
  · have htH₁ : t ∉ H₁ := fun h ↦ ((hQE ▸ (mem_hyperplanesOfCorank_iff.mp hH₁).1) h).2 rfl
    have htH₂ : t ∉ H₂ := fun h ↦ ((hQE ▸ (mem_hyperplanesOfCorank_iff.mp hH₂).1) h).2 rfl
    simpa [Finset.erase_insert htH₁, Finset.erase_insert htH₂] using
      congrArg (fun S : Finset α ↦ S.erase t) h
  · rw [Finset.mem_sdiff, mem_avoidingHyperplanes_iff] at hH'
    have htH' : t ∈ H' := by by_contra hnot; exact hH'.2 ⟨hH'.1, hnot⟩
    have hH'sub : H' ⊆ E := fun x hx ↦
      P.finite_ground.mem_toFinset.mpr ((mem_hyperplanesOfCorank_iff.mp hH'.1).1 hx)
    have hIsub : E \ H' ⊆ E.erase t := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxt ↦ (Finset.mem_sdiff.mp hx).2 (hxt ▸ htH'),
        (Finset.mem_sdiff.mp hx).1⟩
    have herI : Q.finite_ground.toFinset \ (E \ H') = H'.erase t := by
      rw [htoQ]; exact erase_sdiff_complement_eq_erase hH'sub
    refine ⟨H'.erase t, herI ▸ (hmem_iff (E \ H') hIsub).mpr ?_, Finset.insert_erase htH'⟩
    rw [Finset.sdiff_sdiff_eq_self hH'sub]; exact hH'.1

end HyperplaneComplementLemmas

end Papers.arxiv_2509_22142
