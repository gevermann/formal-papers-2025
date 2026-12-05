module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando Bellante, Martin Plávala,
   Alessandro Luongo, "The Generalized Skew Spectrum of Graphs", arXiv:2505.23609 (v1),
   https://arxiv.org/abs/2505.23609. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2505_23609.Defs
public import Papers.arxiv_2505_23609.Sparsity

/-!
# Low-Order Graph Correlations, Substructure Counts, and Eigenvalue Collisions

Formalizes Section 4 Intuition (`paper.tex:497–500`) and Section 7.1 Figure 4 (`paper.tex:742–772`)
for `arXiv:2505.23609v1`, proved under standard Lean axioms:

1. **Edge-count $1$-correlation, $2$-correlation double-coset counts, and $n \le 3$ isomorphism
   completeness** (`L497–499`): exact off-diagonal sum for $1$-correlation on `graphFunction`,
   explicit substructure formulas across all seven double-coset representatives of $S_n$ modulo
   $S_{n-2}$ ($n \ge 4$: edge-count recovery for $g_1, g_2$, shared-vertex edge pairs for
   $g_3, \dots, g_6$, and vertex-disjoint edge pairs for $g_7$), and proof that both $1$- and
   $2$-correlations distinguish loopless symmetric `{0, 1}` graphs on $2 \le n \le 3$ vertices.
2. **Three-correlation $3$-star and triangle substructure counts** (`L500`): exact formulas for
   $\mathcal{S}^{(3)}_f((n-2, n-1), (n-3, n-1))$ (ordered triples of edges sharing a common
   vertex) and $\mathcal{S}^{(3)}_f((n-2, n), (n-2, n-1))$ (ordered triangles).
3. **Eigenvalue and singular-value collision separation** (`L764–772`, Figure 4): explicit
   $2$-vertex directed weighted labeled matrices `figure4MatrixA₁` and `figure4MatrixA₂` that
   are non-isomorphic yet share identical characteristic polynomials and singular-value Gram
   characteristic polynomials, separated by `reducedMultiOrbitSkewSpectrum` on
   `selfLoopOrbitFunction`.
-/

public section
open scoped BigOperators InnerProductSpace Matrix
namespace Papers.arxiv_2505_23609
open Equiv (Perm swap)
open Representation

section IntuitionAndEigenvalueCollision

private lemma sum_perm_eq_card_stabilizer_mul_offDiag {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (∑ g : Perm (Fin n), A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩)) =
      (Fintype.card (Perm.finTwoLastStabilizer n) : ℂ) *
        ∑ p : (Finset.univ : Finset (Fin n)).offDiag, A p.1.1 p.1.2 := by
  let H := Perm.finTwoLastStabilizer n
  have hinv : ∀ (g : Perm (Fin n)) (h : H),
      A ((g * h.1) ⟨n - 1, by omega⟩) ((g * h.1) ⟨n - 2, by omega⟩) =
        A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) := fun g h ↦ by
    simpa only [graphFunction_apply] using
      isRightTwoLastInvariant_iff.mp (isRightTwoLastInvariant_graphFunction hn A) g h
  let qEquiv : (Perm (Fin n) ⧸ H) × H ≃ Perm (Fin n) :=
    { toFun := fun p ↦ Quotient.out p.1 * p.2.1
      invFun := fun g ↦ (QuotientGroup.mk g,
        ⟨(Quotient.out (QuotientGroup.mk g))⁻¹ * g,
          QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk g))⟩)
      left_inv := fun ⟨q, h⟩ ↦ by
        have hq : QuotientGroup.mk (Quotient.out q * h.1) = q := by
          trans QuotientGroup.mk (Quotient.out q)
          · exact QuotientGroup.eq.mpr (by simp)
          · exact Quotient.out_eq q
        refine Prod.ext hq (Subtype.ext ?_)
        dsimp only; rw [hq]; simp
      right_inv := fun g ↦ mul_inv_cancel_left _ _ }
  have hqSum : (∑ g : Perm (Fin n), A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩)) =
      (Fintype.card H : ℂ) *
        ∑ q : Perm (Fin n) ⧸ H,
          A (Quotient.out q ⟨n - 1, by omega⟩) (Quotient.out q ⟨n - 2, by omega⟩) := by
    rw [← Fintype.sum_equiv qEquiv _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
    have hinner : ∀ q : Perm (Fin n) ⧸ H,
        (∑ h : H, A ((qEquiv (q, h)) ⟨n - 1, by omega⟩) ((qEquiv (q, h)) ⟨n - 2, by omega⟩)) =
          (Fintype.card H : ℂ) *
            A (Quotient.out q ⟨n - 1, by omega⟩) (Quotient.out q ⟨n - 2, by omega⟩) :=
      fun q ↦ by
        have hterm : ∀ h : H,
            A ((Quotient.out q * h.1) ⟨n - 1, by omega⟩)
              ((Quotient.out q * h.1) ⟨n - 2, by omega⟩) =
            A (Quotient.out q ⟨n - 1, by omega⟩) (Quotient.out q ⟨n - 2, by omega⟩) :=
          fun h ↦ hinv (Quotient.out q) h
        change (∑ h : H, A ((Quotient.out q * h.1) ⟨n - 1, by omega⟩)
            ((Quotient.out q * h.1) ⟨n - 2, by omega⟩)) = _
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hqSum]; congr 1
  let offEquiv : (Finset.univ : Finset (Fin n)).offDiag ≃ {p : Fin n × Fin n // p.1 ≠ p.2} :=
    { toFun := fun p ↦ ⟨(p.1.2, p.1.1), (Finset.mem_offDiag.mp p.2).2.2.symm⟩
      invFun := fun p ↦ ⟨(p.1.2, p.1.1),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, p.2.symm⟩⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl rfl) }
  refine (Fintype.sum_equiv ((Perm.leftCosetEquivDistinctPair n hn).trans offEquiv.symm) _ _
    fun q ↦ ?_)
  obtain ⟨r, rfl⟩ := (Perm.leftCosetEquivDistinctPair n hn).symm.surjective q
  rcases r with ⟨⟨a, b⟩, hab⟩
  obtain ⟨h2, h1⟩ := Perm.leftCosetEquivDistinctPair_symm_apply_pair n hn a b hab
  simp [offEquiv, h1, h2]

/-- The $1$-correlation of `graphFunction hn A` ($n \ge 2$) equals `(n * (n - 1))⁻¹` times the
sum of off-diagonal entries of $A$, counting directed edges up to normalization. -/
theorem oneCorrelation_graphFunction_eq_edgeSum {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    kCorrelation 1 1 (by decide) (fun g _ ↦ graphFunction hn A g) ![] (fun _ ↦ 0) =
      ((n * (n - 1) : ℂ)⁻¹) *
        ∑ p : (Finset.univ : Finset (Fin n)).offDiag, A p.1.1 p.1.2 := by
  let H := Perm.finTwoLastStabilizer n
  have hcardG : (Fintype.card (Perm (Fin n)) : ℂ) =
      (n * (n - 1) : ℂ) * (Fintype.card H : ℂ) := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    dsimp only [H] at hlag
    simp only [Nat.card_eq_fintype_card, Perm.card_quotient_finTwoLastStabilizer n hn] at hlag
    have hcast : (Fintype.card (Perm (Fin n)) : ℂ) =
        ((n * (n - 1) : ℕ) : ℂ) * (Fintype.card H : ℂ) := by exact_mod_cast hlag
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
    exact hcast
  have hcH : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [kCorrelation_def]
  have hprod : (∑ g : Perm (Fin n), graphFunction hn A g *
      ∏ l : Fin (1 - 1), graphFunction hn A (g * ![] l)) =
      ∑ g : Perm (Fin n), A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) :=
    Finset.sum_congr rfl fun g _ ↦ by
      have hp : (∏ l : Fin (1 - 1), graphFunction hn A (g * ![] l)) = 1 :=
        Finset.prod_eq_one fun l _ ↦ Fin.elim0 l
      rw [hp, mul_one, graphFunction_apply]
  rw [hprod, sum_perm_eq_card_stabilizer_mul_offDiag hn A, hcardG, mul_inv, ← mul_assoc,
    mul_assoc _ (Fintype.card H : ℂ)⁻¹, inv_mul_cancel₀ hcH, mul_one]

private def symm3Bool (a b c : Bool) (i j : Fin 3) : Bool :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then b
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then c
  else false

private lemma symm3Bool_iso_of_edgeSum_eq :
    ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Bool,
      (∑ p : (Finset.univ : Finset (Fin 3)).offDiag,
          if symm3Bool a₁ b₁ c₁ p.1.1 p.1.2 then (1 : ℕ) else 0) =
        (∑ p : (Finset.univ : Finset (Fin 3)).offDiag,
          if symm3Bool a₂ b₂ c₂ p.1.1 p.1.2 then (1 : ℕ) else 0) →
      ∃ σ : Perm (Fin 3), ∀ i j : Fin 3,
        symm3Bool a₁ b₁ c₁ i j = symm3Bool a₂ b₂ c₂ (σ i) (σ j) := by
  decide

private def symm2Bool (a : Bool) (i j : Fin 2) : Bool :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a else false

private lemma symm2Bool_iso_of_edgeSum_eq :
    ∀ a₁ a₂ : Bool,
      (∑ p : (Finset.univ : Finset (Fin 2)).offDiag,
          if symm2Bool a₁ p.1.1 p.1.2 then (1 : ℕ) else 0) =
        (∑ p : (Finset.univ : Finset (Fin 2)).offDiag,
          if symm2Bool a₂ p.1.1 p.1.2 then (1 : ℕ) else 0) →
      ∃ σ : Perm (Fin 2), ∀ i j : Fin 2,
        symm2Bool a₁ i j = symm2Bool a₂ (σ i) (σ j) := by
  decide

/-- For $2 \le n \le 3$, any two loopless symmetric `{0, 1}`-valued graphs with equal
$1$-correlation are graph-isomorphic. -/
theorem areGraphIsomorphic_of_oneCorrelation_eq_le_three {n : ℕ} (hn2 : 2 ≤ n)
    (hn3 : n ≤ 3) {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (hloop₁ : IsLoopless A₁) (hloop₂ : IsLoopless A₂)
    (hsym₁ : A₁.IsSymm) (hsym₂ : A₂.IsSymm)
    (h01₁ : ∀ i j, A₁ i j = 0 ∨ A₁ i j = 1)
    (h01₂ : ∀ i j, A₂ i j = 0 ∨ A₂ i j = 1)
    (hcorr : kCorrelation 1 1 (by decide) (fun g _ ↦ graphFunction hn2 A₁ g) ![] (fun _ ↦ 0) =
      kCorrelation 1 1 (by decide) (fun g _ ↦ graphFunction hn2 A₂ g) ![] (fun _ ↦ 0)) :
    AreGraphIsomorphic A₁ A₂ := by
  classical
  have hl₁ := isLoopless_iff.mp hloop₁
  have hl₂ := isLoopless_iff.mp hloop₂
  rw [oneCorrelation_graphFunction_eq_edgeSum hn2 A₁,
    oneCorrelation_graphFunction_eq_edgeSum hn2 A₂] at hcorr
  have hne : ((n * (n - 1) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))))
  have hsum := mul_left_cancel₀ hne hcorr
  obtain rfl | rfl : n = 2 ∨ n = 3 := by omega
  · let b₁ : Bool := decide (A₁ 0 1 = 1)
    let b₂ : Bool := decide (A₂ 0 1 = 1)
    have hA₁ : ∀ i j : Fin 2, A₁ i j = if symm2Bool b₁ i j then 1 else 0 := fun i j ↦ by
      fin_cases i <;> fin_cases j
      · simp [symm2Bool, hl₁ 0]
      · rcases h01₁ 0 1 with h | h <;> simp [symm2Bool, b₁, h]
      · rw [hsym₁.apply]; rcases h01₁ 0 1 with h | h <;> simp [symm2Bool, b₁, h]
      · simp [symm2Bool, hl₁ 1]
    have hA₂ : ∀ i j : Fin 2, A₂ i j = if symm2Bool b₂ i j then 1 else 0 := fun i j ↦ by
      fin_cases i <;> fin_cases j
      · simp [symm2Bool, hl₂ 0]
      · rcases h01₂ 0 1 with h | h <;> simp [symm2Bool, b₂, h]
      · rw [hsym₂.apply]; rcases h01₂ 0 1 with h | h <;> simp [symm2Bool, b₂, h]
      · simp [symm2Bool, hl₂ 1]
    simp_rw [hA₁, hA₂] at hsum
    have hnat : (∑ p : (Finset.univ : Finset (Fin 2)).offDiag,
        if symm2Bool b₁ p.1.1 p.1.2 then (1 : ℕ) else 0) =
      ∑ p : (Finset.univ : Finset (Fin 2)).offDiag,
        if symm2Bool b₂ p.1.1 p.1.2 then (1 : ℕ) else 0 := by
      apply Nat.cast_injective (R := ℂ)
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hsum
    obtain ⟨σ, hσ⟩ := symm2Bool_iso_of_edgeSum_eq b₁ b₂ hnat
    exact areGraphIsomorphic_iff.mpr ⟨σ, fun i j ↦ by rw [hA₁, hA₂, hσ i j]⟩
  · let a₁ := decide (A₁ 0 1 = 1); let b₁ := decide (A₁ 0 2 = 1); let c₁ := decide (A₁ 1 2 = 1)
    let a₂ := decide (A₂ 0 1 = 1); let b₂ := decide (A₂ 0 2 = 1); let c₂ := decide (A₂ 1 2 = 1)
    have hA₁ : ∀ i j : Fin 3, A₁ i j = if symm3Bool a₁ b₁ c₁ i j then 1 else 0 := fun i j ↦ by
      fin_cases i <;> fin_cases j
      · simp [symm3Bool, hl₁ 0]
      · rcases h01₁ 0 1 with h | h <;> simp [symm3Bool, a₁, h]
      · rcases h01₁ 0 2 with h | h <;> simp [symm3Bool, b₁, h]
      · rw [hsym₁.apply]; rcases h01₁ 0 1 with h | h <;> simp [symm3Bool, a₁, h]
      · simp [symm3Bool, hl₁ 1]
      · rcases h01₁ 1 2 with h | h <;> simp [symm3Bool, c₁, h]
      · rw [hsym₁.apply]; rcases h01₁ 0 2 with h | h <;> simp [symm3Bool, b₁, h]
      · rw [hsym₁.apply]; rcases h01₁ 1 2 with h | h <;> simp [symm3Bool, c₁, h]
      · simp [symm3Bool, hl₁ 2]
    have hA₂ : ∀ i j : Fin 3, A₂ i j = if symm3Bool a₂ b₂ c₂ i j then 1 else 0 := fun i j ↦ by
      fin_cases i <;> fin_cases j
      · simp [symm3Bool, hl₂ 0]
      · rcases h01₂ 0 1 with h | h <;> simp [symm3Bool, a₂, h]
      · rcases h01₂ 0 2 with h | h <;> simp [symm3Bool, b₂, h]
      · rw [hsym₂.apply]; rcases h01₂ 0 1 with h | h <;> simp [symm3Bool, a₂, h]
      · simp [symm3Bool, hl₂ 1]
      · rcases h01₂ 1 2 with h | h <;> simp [symm3Bool, c₂, h]
      · rw [hsym₂.apply]; rcases h01₂ 0 2 with h | h <;> simp [symm3Bool, b₂, h]
      · rw [hsym₂.apply]; rcases h01₂ 1 2 with h | h <;> simp [symm3Bool, c₂, h]
      · simp [symm3Bool, hl₂ 2]
    simp_rw [hA₁, hA₂] at hsum
    have hnat : (∑ p : (Finset.univ : Finset (Fin 3)).offDiag,
        if symm3Bool a₁ b₁ c₁ p.1.1 p.1.2 then (1 : ℕ) else 0) =
      ∑ p : (Finset.univ : Finset (Fin 3)).offDiag,
        if symm3Bool a₂ b₂ c₂ p.1.1 p.1.2 then (1 : ℕ) else 0 := by
      apply Nat.cast_injective (R := ℂ)
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hsum
    obtain ⟨σ, hσ⟩ := symm3Bool_iso_of_edgeSum_eq a₁ b₁ c₁ a₂ b₂ c₂ hnat
    exact areGraphIsomorphic_iff.mpr ⟨σ, fun i j ↦ by rw [hA₁, hA₂, hσ i j]⟩

/-- For $2 \le n \le 3$, equality of $2$-correlations also distinguishes all loopless
symmetric `{0, 1}`-valued graphs up to isomorphism. -/
theorem areGraphIsomorphic_of_twoCorrelation_eq_le_three {n : ℕ} (hn2 : 2 ≤ n)
    (hn3 : n ≤ 3) {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (hloop₁ : IsLoopless A₁) (hloop₂ : IsLoopless A₂)
    (hsym₁ : A₁.IsSymm) (hsym₂ : A₂.IsSymm)
    (h01₁ : ∀ i j, A₁ i j = 0 ∨ A₁ i j = 1)
    (h01₂ : ∀ i j, A₂ i j = 0 ∨ A₂ i j = 1)
    (hcorr : ∀ Gtuple : Fin 1 → Perm (Fin n),
      kCorrelation 2 1 (by decide) (fun g _ ↦ graphFunction hn2 A₁ g) Gtuple (fun _ ↦ 0) =
        kCorrelation 2 1 (by decide) (fun g _ ↦ graphFunction hn2 A₂ g) Gtuple (fun _ ↦ 0)) :
    AreGraphIsomorphic A₁ A₂ := by
  refine areGraphIsomorphic_of_oneCorrelation_eq_le_three hn2 hn3 hloop₁ hloop₂ hsym₁ hsym₂
    h01₁ h01₂ ?_
  have h1 := hcorr (fun _ ↦ 1)
  have hsq : ∀ (A : Matrix (Fin n) (Fin n) ℂ), (∀ i j, A i j = 0 ∨ A i j = 1) →
      kCorrelation 2 1 (by decide) (fun g _ ↦ graphFunction hn2 A g) (fun _ ↦ 1) (fun _ ↦ 0) =
        kCorrelation 1 1 (by decide) (fun g _ ↦ graphFunction hn2 A g) ![] (fun _ ↦ 0) :=
    fun A h01 ↦ by
      rw [kCorrelation_def, kCorrelation_def]; congr 1
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp only [mul_one, graphFunction_apply]
      rcases h01 (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) with h | h <;> simp [h]
  rwa [hsq A₁ h01₁, hsq A₂ h01₂] at h1

private def threeDistinctMap (m : ℕ) (p : Fin (m + 3) × Fin (m + 2) × Fin (m + 1)) :
    {t : Fin (m + 3) × Fin (m + 3) × Fin (m + 3) //
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} :=
  ⟨(p.1, p.1.succAbove p.2.1, p.1.succAbove (p.2.1.succAbove p.2.2)),
    (Fin.succAbove_ne p.1 p.2.1).symm,
    (Fin.succAbove_ne p.1 (p.2.1.succAbove p.2.2)).symm,
    fun h ↦ (Fin.succAbove_ne p.2.1 p.2.2).symm (Fin.succAbove_right_injective h)⟩

private lemma threeDistinctMap_bijective (m : ℕ) :
    Function.Bijective (threeDistinctMap m) := by
  constructor
  · intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    have h1 : a₁ = a₂ := congrArg (fun x ↦ x.1.1) h
    subst h1
    have h2 : a₁.succAbove b₁ = a₁.succAbove b₂ := congrArg (fun x ↦ x.1.2.1) h
    have hb : b₁ = b₂ := Fin.succAbove_right_injective h2
    subst hb
    have h3 : a₁.succAbove (b₁.succAbove c₁) = a₁.succAbove (b₁.succAbove c₂) :=
      congrArg (fun x ↦ x.1.2.2) h
    have hc : c₁ = c₂ :=
      Fin.succAbove_right_injective (Fin.succAbove_right_injective h3)
    rw [hc]
  · rintro ⟨⟨u, v, w⟩, huv, huw, hvw⟩
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq huv.symm
    obtain ⟨c', hc'⟩ := Fin.exists_succAbove_eq huw.symm
    have hbc' : c' ≠ b := fun h ↦ hvw (hb.symm.trans ((congrArg u.succAbove h).symm.trans hc'))
    obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq hbc'
    refine ⟨(u, b, c), Subtype.ext (Prod.ext rfl (Prod.ext hb
      (by dsimp only [threeDistinctMap]; rw [hc, hc'])))⟩

private lemma lastCycleMulEquiv_apply_last (m : ℕ) (a : Fin (m + 1)) (τ : Perm (Fin m)) :
    Perm.lastCycleMulEquiv m (a, τ) (Fin.last m) = a := by
  rw [Perm.lastCycleMulEquiv_apply, Perm.mul_apply, Perm.finCastSuccHom_apply_last,
    Perm.lastCycleTransversal_apply_last]

private lemma lastCycleMulEquiv_apply_castSucc (m : ℕ) (a : Fin (m + 1)) (τ : Perm (Fin m))
    (j : Fin m) :
    Perm.lastCycleMulEquiv m (a, τ) j.castSucc = a.succAbove (τ j) := by
  rw [Perm.lastCycleMulEquiv_apply, Perm.mul_apply, Perm.finCastSuccHom_apply_castSucc,
    Perm.lastCycleTransversal_apply_castSucc]

private lemma sum_perm_three_last {n : ℕ} (hn : 3 ≤ n)
    (F : Fin n → Fin n → Fin n → ℂ) :
    (∑ g : Perm (Fin n), F (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) (g ⟨n - 3, by omega⟩)) =
      (Nat.factorial (n - 3) : ℂ) *
        ∑ t : {t : Fin n × Fin n × Fin n // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2},
          F t.1.1 t.1.2.1 t.1.2.2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let equivPerm : ((Fin (m + 3) × Fin (m + 2) × Fin (m + 1)) × Perm (Fin m)) ≃
      Perm (Fin (m + 3)) :=
    { toFun := fun p ↦ Perm.lastCycleMulEquiv (m + 2)
        (p.1.1, Perm.lastCycleMulEquiv (m + 1) (p.1.2.1, Perm.lastCycleMulEquiv m (p.1.2.2, p.2)))
      invFun := fun σ ↦
        let q := (Perm.lastCycleMulEquiv (m + 2)).symm σ
        let r := (Perm.lastCycleMulEquiv (m + 1)).symm q.2
        let s := (Perm.lastCycleMulEquiv m).symm r.2
        ((q.1, r.1, s.1), s.2)
      left_inv := fun ⟨⟨a, b, c⟩, τ⟩ ↦ by
        dsimp only
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      right_inv := fun σ ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  have hval : ∀ (a : Fin (m + 3)) (b : Fin (m + 2)) (c : Fin (m + 1)) (τ : Perm (Fin m)),
      let σ := equivPerm ((a, b, c), τ)
      σ ⟨m + 3 - 1, by omega⟩ = a ∧
        σ ⟨m + 3 - 2, by omega⟩ = a.succAbove b ∧
        σ ⟨m + 3 - 3, by omega⟩ = a.succAbove (b.succAbove c) := by
    intro a b c τ
    dsimp only [equivPerm]
    simp only [Equiv.coe_fn_mk]
    have i1 : (⟨m + 3 - 1, by omega⟩ : Fin (m + 3)) = Fin.last (m + 2) := Fin.ext (by simp)
    have i2 : (⟨m + 3 - 2, by omega⟩ : Fin (m + 3)) = (Fin.last (m + 1)).castSucc :=
      Fin.ext (by simp)
    have i3 : (⟨m + 3 - 3, by omega⟩ : Fin (m + 3)) = (Fin.last m).castSucc.castSucc :=
      Fin.ext (by simp)
    rw [i1, i2, i3]
    refine ⟨lastCycleMulEquiv_apply_last _ _ _, ?_, ?_⟩
    · rw [lastCycleMulEquiv_apply_castSucc, lastCycleMulEquiv_apply_last]
    · rw [lastCycleMulEquiv_apply_castSucc, lastCycleMulEquiv_apply_castSucc,
        lastCycleMulEquiv_apply_last]
  rw [← Fintype.sum_equiv equivPerm _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  have hsum : (∑ p : Fin (m + 3) × Fin (m + 2) × Fin (m + 1), ∑ τ : Perm (Fin m),
      F (equivPerm (p, τ) ⟨m + 3 - 1, by omega⟩) (equivPerm (p, τ) ⟨m + 3 - 2, by omega⟩)
        (equivPerm (p, τ) ⟨m + 3 - 3, by omega⟩)) =
      (Nat.factorial m : ℂ) *
        ∑ p : Fin (m + 3) × Fin (m + 2) × Fin (m + 1),
          F (threeDistinctMap m p).1.1 (threeDistinctMap m p).1.2.1
            (threeDistinctMap m p).1.2.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨a, b, c⟩ _ ↦ ?_
    have hconst : ∀ τ : Perm (Fin m),
        F (equivPerm ((a, b, c), τ) ⟨m + 3 - 1, by omega⟩)
          (equivPerm ((a, b, c), τ) ⟨m + 3 - 2, by omega⟩)
          (equivPerm ((a, b, c), τ) ⟨m + 3 - 3, by omega⟩) =
        F (threeDistinctMap m (a, b, c)).1.1 (threeDistinctMap m (a, b, c)).1.2.1
          (threeDistinctMap m (a, b, c)).1.2.2 := fun τ ↦ by
      obtain ⟨h1, h2, h3⟩ := hval a b c τ
      rw [h1, h2, h3]; rfl
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum, show m + 3 - 3 = m by omega]; congr 1
  exact Fintype.sum_equiv (Equiv.ofBijective (threeDistinctMap m) (threeDistinctMap_bijective m))
    _ _ fun _ ↦ rfl

private def fourDistinctMap (m : ℕ)
    (p : Fin (m + 4) × Fin (m + 3) × Fin (m + 2) × Fin (m + 1)) :
    {q : (Fin (m + 4) × Fin (m + 4)) × (Fin (m + 4) × Fin (m + 4)) //
      q.1.1 ≠ q.1.2 ∧ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧
      q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2} :=
  ⟨((p.1, p.1.succAbove p.2.1),
      (p.1.succAbove (p.2.1.succAbove p.2.2.1),
        p.1.succAbove (p.2.1.succAbove (p.2.2.1.succAbove p.2.2.2)))),
    (Fin.succAbove_ne p.1 p.2.1).symm,
    (Fin.succAbove_ne p.1 (p.2.1.succAbove p.2.2.1)).symm,
    (Fin.succAbove_ne p.1 (p.2.1.succAbove (p.2.2.1.succAbove p.2.2.2))).symm,
    fun h ↦ (Fin.succAbove_ne p.2.1 p.2.2.1).symm (Fin.succAbove_right_injective h),
    fun h ↦ (Fin.succAbove_ne p.2.1 (p.2.2.1.succAbove p.2.2.2)).symm
      (Fin.succAbove_right_injective h),
    fun h ↦ (Fin.succAbove_ne p.2.2.1 p.2.2.2).symm
      (Fin.succAbove_right_injective (Fin.succAbove_right_injective h))⟩

private lemma fourDistinctMap_bijective (m : ℕ) :
    Function.Bijective (fourDistinctMap m) := by
  constructor
  · intro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
    have h1 : a₁ = a₂ := congrArg (fun x ↦ x.1.1.1) h
    subst h1
    have hb : b₁ = b₂ := Fin.succAbove_right_injective (congrArg (fun x ↦ x.1.1.2) h)
    subst hb
    have hc : c₁ = c₂ := Fin.succAbove_right_injective
      (Fin.succAbove_right_injective (congrArg (fun x ↦ x.1.2.1) h))
    subst hc
    have hd : d₁ = d₂ := Fin.succAbove_right_injective
      (Fin.succAbove_right_injective
        (Fin.succAbove_right_injective (congrArg (fun x ↦ x.1.2.2) h)))
    rw [hd]
  · rintro ⟨⟨⟨u, v⟩, ⟨w, z⟩⟩, huv, huw, huz, hvw, hvz, hwz⟩
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq huv.symm
    obtain ⟨c', hc'⟩ := Fin.exists_succAbove_eq huw.symm
    obtain ⟨d'', hd''⟩ := Fin.exists_succAbove_eq huz.symm
    have hbc' : c' ≠ b := fun h ↦ hvw (hb.symm.trans ((congrArg u.succAbove h).symm.trans hc'))
    have hbd'' : d'' ≠ b :=
      fun h ↦ hvz (hb.symm.trans ((congrArg u.succAbove h).symm.trans hd''))
    have hcd'' : d'' ≠ c' :=
      fun h ↦ hwz (hc'.symm.trans ((congrArg u.succAbove h).symm.trans hd''))
    obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq hbc'
    obtain ⟨d', hd'⟩ := Fin.exists_succAbove_eq hbd''
    have hcd' : d' ≠ c :=
      fun h ↦ hcd'' (hc.symm.trans ((congrArg b.succAbove h).symm.trans hd')).symm
    obtain ⟨d, hd⟩ := Fin.exists_succAbove_eq hcd'
    refine ⟨(u, b, c, d), Subtype.ext (Prod.ext (Prod.ext rfl hb)
      (Prod.ext (by dsimp only [fourDistinctMap]; rw [hc, hc'])
        (by dsimp only [fourDistinctMap]; rw [hd, hd', hd''])))⟩

private lemma sum_perm_four_last {n : ℕ} (hn : 4 ≤ n)
    (F : Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ g : Perm (Fin n), F (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩)
        (g ⟨n - 3, by omega⟩) (g ⟨n - 4, by omega⟩)) =
      (Nat.factorial (n - 4) : ℂ) *
        ∑ q : {q : (Fin n × Fin n) × (Fin n × Fin n) //
            q.1.1 ≠ q.1.2 ∧ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧
            q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2},
          F q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let equivPerm : ((Fin (m + 4) × Fin (m + 3) × Fin (m + 2) × Fin (m + 1)) × Perm (Fin m)) ≃
      Perm (Fin (m + 4)) :=
    { toFun := fun p ↦ Perm.lastCycleMulEquiv (m + 3)
        (p.1.1, Perm.lastCycleMulEquiv (m + 2)
          (p.1.2.1, Perm.lastCycleMulEquiv (m + 1)
            (p.1.2.2.1, Perm.lastCycleMulEquiv m (p.1.2.2.2, p.2))))
      invFun := fun σ ↦
        let q := (Perm.lastCycleMulEquiv (m + 3)).symm σ
        let r := (Perm.lastCycleMulEquiv (m + 2)).symm q.2
        let s := (Perm.lastCycleMulEquiv (m + 1)).symm r.2
        let t := (Perm.lastCycleMulEquiv m).symm s.2
        ((q.1, r.1, s.1, t.1), t.2)
      left_inv := fun ⟨⟨a, b, c, d⟩, τ⟩ ↦ by
        dsimp only
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
      right_inv := fun σ ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply] }
  have hval : ∀ (a : Fin (m + 4)) (b : Fin (m + 3)) (c : Fin (m + 2)) (d : Fin (m + 1))
      (τ : Perm (Fin m)),
      let σ := equivPerm ((a, b, c, d), τ)
      σ ⟨m + 4 - 1, by omega⟩ = a ∧
        σ ⟨m + 4 - 2, by omega⟩ = a.succAbove b ∧
        σ ⟨m + 4 - 3, by omega⟩ = a.succAbove (b.succAbove c) ∧
        σ ⟨m + 4 - 4, by omega⟩ = a.succAbove (b.succAbove (c.succAbove d)) := by
    intro a b c d τ
    dsimp only [equivPerm]
    simp only [Equiv.coe_fn_mk]
    have i1 : (⟨m + 4 - 1, by omega⟩ : Fin (m + 4)) = Fin.last (m + 3) := Fin.ext (by simp)
    have i2 : (⟨m + 4 - 2, by omega⟩ : Fin (m + 4)) = (Fin.last (m + 2)).castSucc :=
      Fin.ext (by simp)
    have i3 : (⟨m + 4 - 3, by omega⟩ : Fin (m + 4)) = (Fin.last (m + 1)).castSucc.castSucc :=
      Fin.ext (by simp)
    have i4 : (⟨m + 4 - 4, by omega⟩ : Fin (m + 4)) =
        (Fin.last m).castSucc.castSucc.castSucc := Fin.ext (by simp)
    rw [i1, i2, i3, i4]
    refine ⟨lastCycleMulEquiv_apply_last _ _ _, ?_, ?_, ?_⟩
    · rw [lastCycleMulEquiv_apply_castSucc, lastCycleMulEquiv_apply_last]
    · rw [lastCycleMulEquiv_apply_castSucc, lastCycleMulEquiv_apply_castSucc,
        lastCycleMulEquiv_apply_last]
    · rw [lastCycleMulEquiv_apply_castSucc, lastCycleMulEquiv_apply_castSucc,
        lastCycleMulEquiv_apply_castSucc, lastCycleMulEquiv_apply_last]
  rw [← Fintype.sum_equiv equivPerm _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  have hsum : (∑ p : Fin (m + 4) × Fin (m + 3) × Fin (m + 2) × Fin (m + 1), ∑ τ : Perm (Fin m),
      F (equivPerm (p, τ) ⟨m + 4 - 1, by omega⟩) (equivPerm (p, τ) ⟨m + 4 - 2, by omega⟩)
        (equivPerm (p, τ) ⟨m + 4 - 3, by omega⟩) (equivPerm (p, τ) ⟨m + 4 - 4, by omega⟩)) =
      (Nat.factorial m : ℂ) *
        ∑ p : Fin (m + 4) × Fin (m + 3) × Fin (m + 2) × Fin (m + 1),
          F (fourDistinctMap m p).1.1.1 (fourDistinctMap m p).1.1.2
            (fourDistinctMap m p).1.2.1 (fourDistinctMap m p).1.2.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ _ ↦ ?_
    have hconst : ∀ τ : Perm (Fin m),
        F (equivPerm ((a, b, c, d), τ) ⟨m + 4 - 1, by omega⟩)
          (equivPerm ((a, b, c, d), τ) ⟨m + 4 - 2, by omega⟩)
          (equivPerm ((a, b, c, d), τ) ⟨m + 4 - 3, by omega⟩)
          (equivPerm ((a, b, c, d), τ) ⟨m + 4 - 4, by omega⟩) =
        F (fourDistinctMap m (a, b, c, d)).1.1.1 (fourDistinctMap m (a, b, c, d)).1.1.2
          (fourDistinctMap m (a, b, c, d)).1.2.1 (fourDistinctMap m (a, b, c, d)).1.2.2 :=
      fun τ ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := hval a b c d τ
        rw [h1, h2, h3, h4]; rfl
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum, show m + 4 - 4 = m by omega]; congr 1
  exact Fintype.sum_equiv (Equiv.ofBijective (fourDistinctMap m) (fourDistinctMap_bijective m))
    _ _ fun _ ↦ rfl

private lemma inv_card_perm_mul_factorial_three {n : ℕ} (hn : 3 ≤ n) :
    ((Fintype.card (Perm (Fin n)) : ℂ)⁻¹) * (Nat.factorial (n - 3) : ℂ) =
      ((n * (n - 1) * (n - 2) : ℂ)⁻¹) := by
  have hfac : Nat.factorial n = n * (n - 1) * (n - 2) * Nat.factorial (n - 3) := by
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : n - 1 = (n - 2) + 1 := by omega
    have h3 : n - 2 = (n - 3) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1, h2, Nat.factorial_succ, ← h2,
      h3, Nat.factorial_succ, ← h3]
    ring
  have hc : (Fintype.card (Perm (Fin n)) : ℂ) =
      (n * (n - 1) * (n - 2) : ℂ) * (Nat.factorial (n - 3) : ℂ) := by
    have hcast : (Fintype.card (Perm (Fin n)) : ℂ) =
        ((n * (n - 1) * (n - 2) * Nat.factorial (n - 3) : ℕ) : ℂ) := by
      rw [Fintype.card_perm, Fintype.card_fin, hfac]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hcast
    exact hcast
  have hf0 : (Nat.factorial (n - 3) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hc, mul_inv, mul_assoc, inv_mul_cancel₀ hf0, mul_one]

private lemma inv_card_perm_mul_factorial_four {n : ℕ} (hn : 4 ≤ n) :
    ((Fintype.card (Perm (Fin n)) : ℂ)⁻¹) * (Nat.factorial (n - 4) : ℂ) =
      ((n * (n - 1) * (n - 2) * (n - 3) : ℂ)⁻¹) := by
  have hfac : Nat.factorial n =
      n * (n - 1) * (n - 2) * (n - 3) * Nat.factorial (n - 4) := by
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : n - 1 = (n - 2) + 1 := by omega
    have h3 : n - 2 = (n - 3) + 1 := by omega
    have h4 : n - 3 = (n - 4) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1, h2, Nat.factorial_succ, ← h2,
      h3, Nat.factorial_succ, ← h3, h4, Nat.factorial_succ, ← h4]
    ring
  have hc : (Fintype.card (Perm (Fin n)) : ℂ) =
      (n * (n - 1) * (n - 2) * (n - 3) : ℂ) * (Nat.factorial (n - 4) : ℂ) := by
    have hcast : (Fintype.card (Perm (Fin n)) : ℂ) =
        ((n * (n - 1) * (n - 2) * (n - 3) * Nat.factorial (n - 4) : ℕ) : ℂ) := by
      rw [Fintype.card_perm, Fintype.card_fin, hfac]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n)] at hcast
    exact hcast
  have hf0 : (Nat.factorial (n - 4) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hc, mul_inv, mul_assoc, inv_mul_cancel₀ hf0, mul_one]

private lemma kCorrelation_one {G : Type*} [Group G] [Fintype G] (d : ℕ)
    (f : G → Fin d → ℂ) (Gtuple : Fin 0 → G) (I : Fin 1 → Fin d) :
    kCorrelation 1 d (by decide) f Gtuple I = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f g (I 0) := by
  rw [kCorrelation_def]; congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hp : (∏ l : Fin (1 - 1), f (g * Gtuple l) (I ⟨l.1 + 1, by omega⟩)) = 1 :=
    Finset.prod_eq_one fun l _ ↦ Fin.elim0 l
  rw [hp, mul_one]; rfl

private lemma kCorrelation_two {G : Type*} [Group G] [Fintype G] (d : ℕ)
    (f : G → Fin d → ℂ) (g₁ : G) (I : Fin 2 → Fin d) :
    kCorrelation 2 d (by decide) f ![g₁] I =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f g (I 0) * f (g * g₁) (I 1) := by
  rw [kCorrelation_def]; congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hp : (∏ l : Fin (2 - 1), f (g * ![g₁] l) (I ⟨l.1 + 1, by omega⟩)) = f (g * g₁) (I 1) := by
    rw [← Fintype.prod_equiv (finCongr (by decide : 1 = 2 - 1))
      (fun _ : Fin 1 ↦ f (g * g₁) (I 1)) _ fun l ↦ by fin_cases l; rfl, Fin.prod_univ_one]
  rw [hp]; rfl

private lemma kCorrelation_three {G : Type*} [Group G] [Fintype G] (d : ℕ)
    (f : G → Fin d → ℂ) (g₁ g₂ : G) (I : Fin 3 → Fin d) :
    kCorrelation 3 d (by decide) f ![g₁, g₂] I =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, f g (I 0) * f (g * g₁) (I 1) * f (g * g₂) (I 2) := by
  rw [kCorrelation_def]; congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hp : (∏ l : Fin (3 - 1), f (g * ![g₁, g₂] l) (I ⟨l.1 + 1, by omega⟩)) =
      f (g * g₁) (I 1) * f (g * g₂) (I 2) := by
    rw [← Fintype.prod_equiv (finCongr (by decide : 2 = 3 - 1))
      (fun l : Fin 2 ↦ if l = 0 then f (g * g₁) (I 1) else f (g * g₂) (I 2)) _
      fun l ↦ by fin_cases l <;> rfl, Fin.prod_univ_two]
    simp
  rw [hp, ← mul_assoc]; rfl

/-- For an undirected `{0, 1}`-valued graph $A$ ($n \ge 4$), the $2$-correlation at double-coset
representatives $r = 0$ (`1`) and $r = 1$ (`swap ⟨n - 2⟩ ⟨n - 1⟩`) equals its $1$-correlation. -/
theorem twoCorrelation_doubleCoset_zero_or_one_eq {n : ℕ} (hn : 4 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hsym : A.IsSymm)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) {r : Fin 7} (hr : r = 0 ∨ r = 1) :
    kCorrelation 2 1 (by decide) (fun g _ ↦ graphFunction (by omega) A g)
        ![Perm.doubleCosetRep n hn r] (fun _ ↦ 0) =
      kCorrelation 1 1 (by decide) (fun g _ ↦ graphFunction (by omega) A g) ![] (fun _ ↦ 0) := by
  rw [kCorrelation_two, kCorrelation_one]; congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [graphFunction_apply, Perm.mul_apply]
  rcases hr with rfl | rfl
  · rw [Perm.doubleCosetRep_zero, Perm.one_apply]
    rcases h01 (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) with h | h <;> simp [h]
  · have h1 := Perm.doubleCosetRep_apply_sub_one n hn 1
    have h2 := Perm.doubleCosetRep_apply_sub_two n hn 1
    dsimp only at h1 h2
    rw [h1, h2, hsym.apply (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩)]
    rcases h01 (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) with h | h <;> simp [h]

/-- For a symmetric adjacency matrix $A$ ($n \ge 4$) and double-coset representatives
$r \in \{2, 3, 4, 5\}$, `kCorrelation 2` equals $(n (n - 1) (n - 2))^{-1}$ times the sum of
$A_{u, v} A_{u, w}$ over ordered triples of distinct vertices $(u, v, w)$ — counting ordered
pairs of edges sharing a common vertex $u$ when $A$ is `{0, 1}`-valued. -/
theorem twoCorrelation_doubleCoset_two_to_five_eq {n : ℕ} (hn : 4 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hsym : A.IsSymm) {r : Fin 7}
    (hr : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) :
    kCorrelation 2 1 (by decide) (fun g _ ↦ graphFunction (by omega) A g)
        ![Perm.doubleCosetRep n hn r] (fun _ ↦ 0) =
      ((n * (n - 1) * (n - 2) : ℂ)⁻¹) *
        ∑ t : {t : Fin n × Fin n × Fin n // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2},
          A t.1.1 t.1.2.1 * A t.1.1 t.1.2.2 := by
  have hn3 : 3 ≤ n := by omega
  rw [kCorrelation_two]
  have h1 := Perm.doubleCosetRep_apply_sub_one n hn r
  have h2 := Perm.doubleCosetRep_apply_sub_two n hn r
  let swapT : {t : Fin n × Fin n × Fin n // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} ≃
      {t : Fin n × Fin n × Fin n // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} :=
    { toFun := fun t ↦ ⟨(t.1.2.1, t.1.1, t.1.2.2), t.2.1.symm, t.2.2.2, t.2.2.1⟩
      invFun := fun t ↦ ⟨(t.1.2.1, t.1.1, t.1.2.2), t.2.1.symm, t.2.2.2, t.2.2.1⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  rcases hr with rfl | rfl | rfl | rfl
  · dsimp only at h1 h2
    have hsum : (∑ g : Perm (Fin n),
        graphFunction (by omega) A g *
          graphFunction (by omega) A (g * Perm.doubleCosetRep n hn 2)) =
        ∑ g : Perm (Fin n),
          A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) *
            A (g ⟨n - 1, by omega⟩) (g ⟨n - 3, by omega⟩) :=
      Finset.sum_congr rfl fun g _ ↦ by
        simp only [graphFunction_apply, Perm.mul_apply]; rw [h1, h2]
    rw [hsum, sum_perm_three_last hn3 (fun u v w ↦ A u v * A u w), ← mul_assoc,
      inv_card_perm_mul_factorial_three hn3]
  · dsimp only at h1 h2
    have hsum : (∑ g : Perm (Fin n),
        graphFunction (by omega) A g *
          graphFunction (by omega) A (g * Perm.doubleCosetRep n hn 3)) =
        ∑ g : Perm (Fin n),
          A (g ⟨n - 2, by omega⟩) (g ⟨n - 1, by omega⟩) *
            A (g ⟨n - 2, by omega⟩) (g ⟨n - 3, by omega⟩) :=
      Finset.sum_congr rfl fun g _ ↦ by
        simp only [graphFunction_apply, Perm.mul_apply]; rw [h1, h2]
        rw [hsym.apply (g ⟨n - 2, by omega⟩) (g ⟨n - 1, by omega⟩),
          hsym.apply (g ⟨n - 2, by omega⟩) (g ⟨n - 3, by omega⟩)]
    rw [hsum, sum_perm_three_last hn3 (fun u v w ↦ A v u * A v w)]
    have heqv := Fintype.sum_equiv swapT
      (fun t ↦ A t.1.2.1 t.1.1 * A t.1.2.1 t.1.2.2)
      (fun t ↦ A t.1.1 t.1.2.1 * A t.1.1 t.1.2.2) (fun _ ↦ rfl)
    rw [heqv, ← mul_assoc, inv_card_perm_mul_factorial_three hn3]
  · dsimp only at h1 h2
    have hsum : (∑ g : Perm (Fin n),
        graphFunction (by omega) A g *
          graphFunction (by omega) A (g * Perm.doubleCosetRep n hn 4)) =
        ∑ g : Perm (Fin n),
          A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) *
            A (g ⟨n - 1, by omega⟩) (g ⟨n - 3, by omega⟩) :=
      Finset.sum_congr rfl fun g _ ↦ by
        simp only [graphFunction_apply, Perm.mul_apply]; rw [h1, h2]
        rw [hsym.apply (g ⟨n - 1, by omega⟩) (g ⟨n - 3, by omega⟩)]
    rw [hsum, sum_perm_three_last hn3 (fun u v w ↦ A u v * A u w), ← mul_assoc,
      inv_card_perm_mul_factorial_three hn3]
  · dsimp only at h1 h2
    have hsum : (∑ g : Perm (Fin n),
        graphFunction (by omega) A g *
          graphFunction (by omega) A (g * Perm.doubleCosetRep n hn 5)) =
        ∑ g : Perm (Fin n),
          A (g ⟨n - 2, by omega⟩) (g ⟨n - 1, by omega⟩) *
            A (g ⟨n - 2, by omega⟩) (g ⟨n - 3, by omega⟩) :=
      Finset.sum_congr rfl fun g _ ↦ by
        simp only [graphFunction_apply, Perm.mul_apply]; rw [h1, h2]
        rw [hsym.apply (g ⟨n - 2, by omega⟩) (g ⟨n - 1, by omega⟩)]
    rw [hsum, sum_perm_three_last hn3 (fun u v w ↦ A v u * A v w)]
    have heqv := Fintype.sum_equiv swapT
      (fun t ↦ A t.1.2.1 t.1.1 * A t.1.2.1 t.1.2.2)
      (fun t ↦ A t.1.1 t.1.2.1 * A t.1.1 t.1.2.2) (fun _ ↦ rfl)
    rw [heqv, ← mul_assoc, inv_card_perm_mul_factorial_three hn3]

/-- For an adjacency matrix $A$ ($n \ge 4$) and the seventh double-coset representative $r = 6$
($(n-3, n-1)(n-2, n)$), `kCorrelation 2` equals $(n (n - 1) (n - 2) (n - 3))^{-1}$ times the
sum of $A_{u, v} A_{w, z}$ over ordered quadruples of pairwise distinct vertices $(u, v, w, z)$
— counting ordered pairs of vertex-disjoint edges when $A$ is `{0, 1}`-valued. -/
theorem twoCorrelation_doubleCoset_six_eq {n : ℕ} (hn : 4 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    kCorrelation 2 1 (by decide) (fun g _ ↦ graphFunction (by omega) A g)
        ![Perm.doubleCosetRep n hn 6] (fun _ ↦ 0) =
      ((n * (n - 1) * (n - 2) * (n - 3) : ℂ)⁻¹) *
        ∑ q : {q : (Fin n × Fin n) × (Fin n × Fin n) //
            q.1.1 ≠ q.1.2 ∧ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧
            q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2},
          A q.1.1.1 q.1.1.2 * A q.1.2.1 q.1.2.2 := by
  rw [kCorrelation_two]
  have hsum : (∑ g : Perm (Fin n),
      graphFunction (by omega) A g *
        graphFunction (by omega) A (g * Perm.doubleCosetRep n hn 6)) =
      ∑ g : Perm (Fin n),
        A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) *
          A (g ⟨n - 3, by omega⟩) (g ⟨n - 4, by omega⟩) :=
    Finset.sum_congr rfl fun g _ ↦ by
      simp only [graphFunction_apply, Perm.mul_apply,
        Perm.doubleCosetRep_six_apply_sub_one, Perm.doubleCosetRep_six_apply_sub_two]
  rw [hsum, sum_perm_four_last hn (fun u v w z ↦ A u v * A w z), ← mul_assoc,
    inv_card_perm_mul_factorial_four hn]

/-- For an adjacency matrix $A$ ($n \ge 4$), `kCorrelation 3` at
$((n-2, n-1), (n-3, n-1))$ equals $(n (n - 1) (n - 2) (n - 3))^{-1}$ times the sum of
$A_{u, v_1} A_{u, v_2} A_{u, v_3}$ over ordered quadruples of pairwise distinct vertices
$(u, v_1, v_2, v_3)$ — proportional to triples of edges sharing a common vertex $u$ ($3$-stars)
when $A$ is `{0, 1}`-valued. -/
theorem threeCorrelation_star_eq {n : ℕ} (hn : 4 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    kCorrelation 3 1 (by decide) (fun g _ ↦ graphFunction (by omega) A g)
        ![swap ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩,
          swap ⟨n - 4, by omega⟩ ⟨n - 2, by omega⟩] (fun _ ↦ 0) =
      ((n * (n - 1) * (n - 2) * (n - 3) : ℂ)⁻¹) *
        ∑ q : {q : (Fin n × Fin n) × (Fin n × Fin n) //
            q.1.1 ≠ q.1.2 ∧ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧
            q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2},
          A q.1.1.1 q.1.1.2 * A q.1.1.1 q.1.2.1 * A q.1.1.1 q.1.2.2 := by
  have h12 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by simp [Fin.ext_iff]; omega
  have h13 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 3, by omega⟩ := by simp [Fin.ext_iff]; omega
  have h14 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 4, by omega⟩ := by simp [Fin.ext_iff]; omega
  rw [kCorrelation_three]
  have hsum : (∑ g : Perm (Fin n),
      graphFunction (by omega) A g *
        graphFunction (by omega) A (g * swap ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩) *
        graphFunction (by omega) A (g * swap ⟨n - 4, by omega⟩ ⟨n - 2, by omega⟩)) =
      ∑ g : Perm (Fin n),
        A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) *
          A (g ⟨n - 1, by omega⟩) (g ⟨n - 3, by omega⟩) *
          A (g ⟨n - 1, by omega⟩) (g ⟨n - 4, by omega⟩) :=
    Finset.sum_congr rfl fun g _ ↦ by
      simp only [graphFunction_apply, Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne h13 h12, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h14 h12]
  rw [hsum, sum_perm_four_last hn (fun u v₁ v₂ v₃ ↦ A u v₁ * A u v₂ * A u v₃), ← mul_assoc,
    inv_card_perm_mul_factorial_four hn]

/-- For a symmetric adjacency matrix $A$ ($n \ge 3$), `kCorrelation 3` at
$((n-2, n), (n-2, n-1))$ equals $(n (n - 1) (n - 2))^{-1}$ times the sum of
$A_{u, v} A_{v, w} A_{w, u}$ over ordered triples of distinct vertices $(u, v, w)$ —
proportional to triangles when $A$ is `{0, 1}`-valued. -/
theorem threeCorrelation_triangle_eq {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hsym : A.IsSymm) :
    kCorrelation 3 1 (by decide) (fun g _ ↦ graphFunction (by omega) A g)
        ![swap ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩,
          swap ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩] (fun _ ↦ 0) =
      ((n * (n - 1) * (n - 2) : ℂ)⁻¹) *
        ∑ t : {t : Fin n × Fin n × Fin n // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2},
          A t.1.1 t.1.2.1 * A t.1.2.1 t.1.2.2 * A t.1.2.2 t.1.1 := by
  have h12 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by simp [Fin.ext_iff]; omega
  have h13 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 3, by omega⟩ := by simp [Fin.ext_iff]; omega
  have h23 : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 3, by omega⟩ := by simp [Fin.ext_iff]; omega
  rw [kCorrelation_three]
  have hsum : (∑ g : Perm (Fin n),
      graphFunction (by omega) A g *
        graphFunction (by omega) A (g * swap ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩) *
        graphFunction (by omega) A (g * swap ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩)) =
      ∑ g : Perm (Fin n),
        A (g ⟨n - 1, by omega⟩) (g ⟨n - 2, by omega⟩) *
          A (g ⟨n - 2, by omega⟩) (g ⟨n - 3, by omega⟩) *
          A (g ⟨n - 3, by omega⟩) (g ⟨n - 1, by omega⟩) :=
    Finset.sum_congr rfl fun g _ ↦ by
      simp only [graphFunction_apply, Perm.mul_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h23 h12.symm,
        Equiv.swap_apply_of_ne_of_ne h13 h12]
      rw [hsym.apply (g ⟨n - 2, by omega⟩) (g ⟨n - 3, by omega⟩),
        hsym.apply (g ⟨n - 3, by omega⟩) (g ⟨n - 1, by omega⟩)]
  rw [hsum, sum_perm_three_last hn (fun u v w ↦ A u v * A v w * A w u), ← mul_assoc,
    inv_card_perm_mul_factorial_three hn]

/-- First directed weighted labeled graph matrix $A_1 = \begin{psmallmatrix} 1 & 1 \\ 2 & 2
\end{psmallmatrix}$ exhibiting eigenvalue and singular-value collision. -/
def figure4MatrixA₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 2

theorem figure4MatrixA₁_def :
    figure4MatrixA₁ = Matrix.of fun i _ ↦ if i = 0 then 1 else 2 := (rfl)

@[simp, grind =]
theorem figure4MatrixA₁_apply (i j : Fin 2) :
    figure4MatrixA₁ i j = if i = 0 then 1 else 2 := (rfl)

/-- Second directed weighted labeled graph matrix $A_2 = \begin{psmallmatrix} 2 & 1 \\ 2 & 1
\end{psmallmatrix}$ exhibiting eigenvalue and singular-value collision. -/
def figure4MatrixA₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun _ j ↦ if j = 0 then 2 else 1

theorem figure4MatrixA₂_def :
    figure4MatrixA₂ = Matrix.of fun _ j ↦ if j = 0 then 2 else 1 := (rfl)

@[simp, grind =]
theorem figure4MatrixA₂_apply (i j : Fin 2) :
    figure4MatrixA₂ i j = if j = 0 then 2 else 1 := (rfl)

/-- The two $2$-vertex directed weighted labeled graphs `figure4MatrixA₁` and
`figure4MatrixA₂` are non-isomorphic, share identical characteristic polynomials (`X^2 - 3X`)
and identical Gram characteristic polynomials (`X^2 - 10X`, hence identical singular values),
and yet are separated by the $2$-orbit `reducedMultiOrbitSkewSpectrum` of
`selfLoopOrbitFunction`. -/
theorem figure4_eigenvalue_collision_separated_by_twoOrbit :
    ¬ AreGraphIsomorphic figure4MatrixA₁ figure4MatrixA₂ ∧
    figure4MatrixA₁.charpoly = figure4MatrixA₂.charpoly ∧
    (figure4MatrixA₁ᴴ * figure4MatrixA₁).charpoly =
      (figure4MatrixA₂ᴴ * figure4MatrixA₂).charpoly ∧
    ∃ (g₁ : Perm (Fin 2)) (lam : (2 : ℕ).Partition) (I : Fin 3 → Fin 2),
      reducedMultiOrbitSkewSpectrum 2 (selfLoopOrbitFunction (by decide) figure4MatrixA₁)
          g₁ lam.spechtUnitaryRep (Perm.finTwoLastStabilizer 2) I ≠
        reducedMultiOrbitSkewSpectrum 2 (selfLoopOrbitFunction (by decide) figure4MatrixA₂)
          g₁ lam.spechtUnitaryRep (Perm.finTwoLastStabilizer 2) I := by
  refine ⟨?_, ?_, ?_, 1, Nat.Partition.indiscrete 2, ![0, 1, 0], ?_⟩
  · intro hiso
    obtain ⟨σ, hσ⟩ := areGraphIsomorphic_iff.mp hiso
    have h00 := hσ 0 0; have h01 := hσ 0 1
    have hs0 : σ 0 = 1 := by
      rcases Fin.eq_zero_or_eq_succ (σ 0) with h | ⟨k, h⟩
      · rw [h] at h00; norm_num [figure4MatrixA₁, figure4MatrixA₂] at h00
      · rw [Subsingleton.elim k 0] at h; exact h
    have hs1 : σ 1 = 1 := by
      rcases Fin.eq_zero_or_eq_succ (σ 1) with h | ⟨k, h⟩
      · rw [h] at h01; norm_num [figure4MatrixA₁, figure4MatrixA₂] at h01
      · rw [Subsingleton.elim k 0] at h; exact h
    exact absurd (σ.injective (hs0.trans hs1.symm)) (by decide)
  · rw [Matrix.charpoly, Matrix.charpoly, Matrix.det_fin_two, Matrix.det_fin_two]
    simp [Matrix.charmatrix, figure4MatrixA₁, figure4MatrixA₂]
    ring
  · rw [Matrix.charpoly, Matrix.charpoly, Matrix.det_fin_two, Matrix.det_fin_two]
    simp [Matrix.charmatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      figure4MatrixA₁, figure4MatrixA₂, map_ofNat]
    ring
  · intro heq
    have hsub : ∀ h : Perm.finTwoLastStabilizer 2, (h : Perm (Fin 2)) = 1 := fun h ↦ by
      refine Perm.ext fun x ↦ ?_
      rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨k, rfl⟩
      · simpa using Perm.finTwoLastStabilizer_apply_sub_two (by decide) h.2
      · rw [Subsingleton.elim k 0]
        simpa using Perm.finTwoLastStabilizer_apply_sub_one (by decide) h.2
    have hproj : subgroupTrivialProjector (Nat.Partition.indiscrete 2).spechtUnitaryRep
        (Perm.finTwoLastStabilizer 2) = LinearMap.id := by
      refine LinearMap.ext fun v ↦ ?_
      rw [subgroupTrivialProjector_apply]
      have hsum : ∑ h : Perm.finTwoLastStabilizer 2,
          (Nat.Partition.indiscrete 2).spechtUnitaryRep h.1 v =
          (Fintype.card (Perm.finTwoLastStabilizer 2) : ℂ) • v := by
        simp_rw [hsub, map_one, one_apply_eq_self, Finset.sum_const, Finset.card_univ,
          Nat.cast_smul_eq_nsmul]
      rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
        one_smul, LinearMap.id_apply]
    rw [reducedMultiOrbitSkewSpectrum_eq_subgroupTrivialProjector_comp 2 _ 1 _
        (Nat.Partition.spechtUnitaryRep_isUnitary _) (Perm.finTwoLastStabilizer 2),
      reducedMultiOrbitSkewSpectrum_eq_subgroupTrivialProjector_comp 2 _ 1 _
        (Nat.Partition.spechtUnitaryRep_isUnitary _) (Perm.finTwoLastStabilizer 2),
      hproj, LinearMap.id_comp, LinearMap.id_comp] at heq
    have hswap : (![0, 1, 0] : Fin 3 → Fin 2) = (![1, 0, 0] : Fin 3 → Fin 2) ∘ swap 0 1 := by
      ext i; fin_cases i <;> decide
    rw [hswap, ← kSpectrum_three_eq_multiOrbitSkewSpectrum 2 _ (fun _ ↦ 1) _ ![1, 0, 0],
      ← kSpectrum_three_eq_multiOrbitSkewSpectrum 2 _ (fun _ ↦ 1) _ ![1, 0, 0]] at heq
    have htr := congrArg (LinearMap.trace ℂ _) heq
    rw [kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation 3 2 (by decide) _
        (fun _ ↦ 1) _ (Nat.Partition.spechtUnitaryRep_isUnitary _) ![1, 0, 0],
      kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation 3 2 (by decide) _
        (fun _ ↦ 1) _ (Nat.Partition.spechtUnitaryRep_isUnitary _) ![1, 0, 0],
      trace_normalizedFourierTransform_indiscrete,
      trace_normalizedFourierTransform_indiscrete] at htr
    let e2 : Fin 2 ≃ Perm (Fin 2) :=
      { toFun := fun p ↦ if p = 0 then 1 else swap 0 1
        invFun := fun σ ↦ if σ = 1 then 0 else 1
        left_inv := fun p ↦ by fin_cases p <;> decide
        right_inv := fun σ ↦ by revert σ; decide }
    have hsum2 : ∀ F : Perm (Fin 2) → ℂ, ∑ g : Perm (Fin 2), F g = F 1 + F (swap 0 1) :=
      fun F ↦ by rw [← Fintype.sum_equiv e2 _ _ fun _ ↦ rfl, Fin.sum_univ_two]; rfl
    have hcard2 : Fintype.card (Perm (Fin 2)) = 2 := by
      rw [Fintype.card_perm, Fintype.card_fin]; rfl
    have hprod1 : ∀ (f : Perm (Fin 2) → Fin 2 → ℂ) (g : Perm (Fin 2))
        (Gtuple : Fin (3 - 1) → Perm (Fin 2)) (I : Fin 3 → Fin 2),
        (∏ l : Fin (3 - 2), f (g * Gtuple ⟨l.1, by omega⟩) (I ⟨l.1, by omega⟩)) =
          f (g * Gtuple ⟨0, by decide⟩) (I 0) := fun f g Gtuple I ↦ by
      rw [← Fintype.prod_equiv (finCongr (by decide : 1 = 3 - 2))
        (fun _ : Fin 1 ↦ f (g * Gtuple ⟨0, by decide⟩) (I 0)) _
        fun l ↦ by fin_cases l; rfl, Fin.prod_univ_one]
    simp_rw [hermitianKCorrelation_def, hprod1] at htr
    simp only [hsum2, hcard2, selfLoopOrbitFunction_apply, figure4MatrixA₁_apply,
      figure4MatrixA₂_apply] at htr
    have h10 : ((Fin.snoc (fun _ : Fin 1 ↦ (1 : Perm (Fin 2))) 1 : Fin 2 → Perm (Fin 2))
        (finCongr (by decide : 3 - 1 = 1 + 1) ⟨0, by decide⟩)) = 1 := by simp [Fin.snoc]
    have h11 : ((Fin.snoc (fun _ : Fin 1 ↦ (1 : Perm (Fin 2))) 1 : Fin 2 → Perm (Fin 2))
        (finCongr (by decide : 3 - 1 = 1 + 1) ⟨3 - 2, by decide⟩)) = 1 := by simp [Fin.snoc]
    have hs0 : ((Fin.snoc (fun _ : Fin 1 ↦ (1 : Perm (Fin 2))) (swap 0 1) :
        Fin 2 → Perm (Fin 2))
        (finCongr (by decide : 3 - 1 = 1 + 1) ⟨0, by decide⟩)) = 1 := by simp [Fin.snoc]
    have hs1 : ((Fin.snoc (fun _ : Fin 1 ↦ (1 : Perm (Fin 2))) (swap 0 1) :
        Fin 2 → Perm (Fin 2))
        (finCongr (by decide : 3 - 1 = 1 + 1) ⟨3 - 2, by decide⟩)) = swap 0 1 := by
      simp [Fin.snoc]
    have hi0 : (![1, 0, 0] : Fin 3 → Fin 2) 0 = 1 := rfl
    have hi1 : (![1, 0, 0] : Fin 3 → Fin 2) ⟨3 - 2, by decide⟩ = 0 := rfl
    have hi2 : (![1, 0, 0] : Fin 3 → Fin 2) ⟨3 - 1, by decide⟩ = 0 := rfl
    simp only [Function.comp_apply, h10, h11, hs0, hs1, hi0, hi1, hi2] at htr
    norm_num [Perm.mul_apply] at htr

end IntuitionAndEigenvalueCollision
end Papers.arxiv_2505_23609
