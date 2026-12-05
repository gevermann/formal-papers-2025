module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.NoetherTheorems
public import Papers.arxiv_2508_10540.VariationalCalculus
public import Papers.arxiv_2508_10540.VariationalJet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Section 3 (Part I): Parameter-Derivative Current Expansion and Boundary Bridge

Formalizes the multi-index parameter-derivative expansion `J^{μ_0}(ε)` (`\eqref{dof}`) and the
explicit bridge from Section 2's vertical boundary current `boundaryCurrentBVert` to
`expandedCurrent (bVertJetCoeff L φ f)` from Section 3 of Nuno Barros e Sá, *"Improper currents in
theories with local invariance"* (`arXiv:2508.10540v1`), under standard Lean axioms.

## Main Definitions and Theorems

* `SymCoeff`, `CurrentCoeff`: parameter-derivative coefficient families for field variations and
  expanded Noether currents.
* `appendAfterCurrentIdx`: multi-index concatenation `(μ_0, …, μ_i, ν_1, …, ν_l)`.
* `expandedCurrent`, `contDiff_top_expandedCurrent`, `hasCompactSupport_expandedCurrent`:
  parameter-derivative current expansion (`\eqref{dof}`) and its regularity.
* `jetCoeffStep`, `jetCoeffIter`: Leibniz jet-coefficient updates under iterated partial
  differentiation.
* `bVertSummandCoeff`, `bVertJetCoeff`, `isPrefixSymmetric_bVertJetCoeff`,
  `contDiff_top_bVertJetCoeff`, `boundaryCurrentBVert_eq_expandedCurrent`: explicit bridge showing
  `boundaryCurrentBVert L φ (localSymmetryVariation f ε) = expandedCurrent (bVertJetCoeff L φ f) ε`.

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open MeasureTheory Topology Filter
open scoped ContDiff

/-- Parameter-derivative coefficient tensor family for local symmetry variations. -/
abbrev SymCoeff (D N A m : ℕ) : Type :=
  Fin N → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ

/-- Parameter-derivative coefficient tensor family for expanded Noether currents. -/
abbrev CurrentCoeff (D A P : ℕ) : Type :=
  Fin A → (i : Fin (P + 1)) → (Fin (i.1 + 1) → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ

/-! ### 1. Multi-Index Combinatorics and Current Expansion -/

/-- Multi-index concatenation `(μ_0, …, μ_i, ν_1, …, ν_l)` typed at `Fin (i + l + 1) → Fin D`. -/
def appendAfterCurrentIdx {D i l : ℕ} (μ : Fin (i + 1) → Fin D) (ν : Fin l → Fin D) :
    Fin (i + l + 1) → Fin D :=
  fun k ↦ if hk : k.1 < i + 1 then μ ⟨k.1, hk⟩ else ν ⟨k.1 - (i + 1), by have := k.2; omega⟩

/-- Pointwise evaluation equation for `appendAfterCurrentIdx`. -/
theorem appendAfterCurrentIdx_apply {D i l : ℕ} (μ : Fin (i + 1) → Fin D) (ν : Fin l → Fin D)
    (k : Fin (i + l + 1)) :
    appendAfterCurrentIdx μ ν k =
      if hk : k.1 < i + 1 then μ ⟨k.1, hk⟩ else ν ⟨k.1 - (i + 1), by have := k.2; omega⟩ :=
  rfl

/-- Appending an empty multi-index leaves the `(i + 1)`-tuple unchanged. -/
@[simp]
theorem appendAfterCurrentIdx_zero {D i : ℕ} (μ : Fin (i + 1) → Fin D) (ν : Fin 0 → Fin D) :
    appendAfterCurrentIdx μ ν = μ := by
  funext k; simp [appendAfterCurrentIdx, k.2]

/-- Shifting a snoc-extended multi-index inside `appendAfterCurrentIdx` yields a cons-extended
tail multi-index up to `finCongr`. -/
theorem appendAfterCurrentIdx_snoc_eq_cons {D i l : ℕ} (μ : Fin (i + 1) → Fin D)
    (ν₀ : Fin D) (ν : Fin l → Fin D) :
    appendAfterCurrentIdx (Fin.snoc μ ν₀) ν =
      appendAfterCurrentIdx μ (Fin.cons ν₀ ν) ∘ finCongr (by omega) := by
  funext ⟨k, hk⟩; dsimp only [Function.comp_apply, appendAfterCurrentIdx]
  by_cases h1 : k < i + 1
  · have ha : k < i + 1 + 1 := by omega
    simp only [ha, ↓reduceDIte, finCongr_apply, Fin.val_cast, h1]
    rw [show (⟨k, ha⟩ : Fin (i + 1 + 1)) = (⟨k, h1⟩ : Fin (i + 1)).castSucc from rfl,
      Fin.snoc_castSucc]
  · by_cases h2 : k = i + 1
    · subst h2
      have hb : ¬(finCongr (by omega : i + 1 + l + 1 = i + l + 1 + 1)
          ⟨i + 1, hk⟩).1 < i + 1 := by simp
      simp only [Nat.lt_succ_self, hb, ↓reduceDIte]
      rw [show (⟨i + 1, Nat.lt_succ_self (i + 1)⟩ : Fin (i + 1 + 1)) = Fin.last (i + 1) from rfl,
        Fin.snoc_last, show (⟨(finCongr _ ⟨i + 1, hk⟩).1 - (i + 1), _⟩ : Fin (l + 1)) = 0 from
          Fin.ext (by simp), Fin.cons_zero]
    · have hb : ¬(finCongr (by omega : i + 1 + l + 1 = i + l + 1 + 1) ⟨k, hk⟩).1 < i + 1 := by
        simp [h1]
      simp only [show ¬k < i + 1 + 1 by omega, hb, ↓reduceDIte]
      rw [show (⟨(finCongr _ ⟨k, hk⟩).1 - (i + 1), _⟩ : Fin (l + 1)) =
        (⟨k - (i + 1 + 1), by omega⟩ : Fin l).succ from by ext; simp; omega, Fin.cons_succ]

/-- Appending to a singleton current multi-index `(fun _ ↦ μ₀)` agrees with `Fin.cons μ₀`. -/
theorem appendAfterCurrentIdx_single_eq_cons {D l : ℕ} (μ₀ : Fin D) (ν : Fin l → Fin D) :
    appendAfterCurrentIdx (fun _ : Fin 1 ↦ μ₀) ν = Fin.cons μ₀ ν ∘ finCongr (by omega) := by
  funext ⟨k, hk⟩; cases k with
  | zero => rfl
  | succ k =>
    change ν ⟨k, _⟩ = (Fin.cons μ₀ ν : Fin (l + 1) → Fin D)
      (finCongr (by omega : 0 + l + 1 = l + 1) ⟨k + 1, hk⟩)
    rw [show finCongr (by omega : 0 + l + 1 = l + 1) ⟨k + 1, hk⟩ =
      (⟨k, by omega⟩ : Fin l).succ from Fin.ext rfl, Fin.cons_succ]

/-- Appending a 1-element multi-index equals `Fin.snoc`. -/
theorem appendAfterCurrentIdx_one {D i : ℕ} (μ : Fin (i + 1) → Fin D) (ν₀ : Fin D) :
    appendAfterCurrentIdx μ (fun _ : Fin 1 ↦ ν₀) = Fin.snoc μ ν₀ := by
  funext ⟨k, hk⟩; dsimp only [appendAfterCurrentIdx, Fin.snoc]
  by_cases h1 : k < i + 1
  · simp [h1]
  · have h2 : k = i + 1 := by omega
    subst h2; simp

/-- Commuting a snoc-appended coordinate derivative to the front of `iteratedPartial` for smooth
functions. -/
theorem iteratedPartial_snoc_eq_cons {D k : ℕ} (α : Fin k → Fin D) (ν : Fin D)
    {g : EuclideanSpace ℝ (Fin D) → ℝ} (hg : ContDiff ℝ ∞ g) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial (Fin.snoc α ν) g x = iteratedPartial (Fin.cons ν α) g x := by
  let σ : Equiv.Perm (Fin (k + 1)) :=
    ⟨Fin.lastCases 0 Fin.succ, Fin.cases (Fin.last k) Fin.castSucc,
     fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i,
     fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i⟩
  rw [show Fin.snoc α ν = Fin.cons ν α ∘ σ from by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [σ]]
  exact iteratedPartial_comp_perm (Fin.cons ν α) σ hg x

/-- Reindexing `iteratedPartial` along a definitional equality of order `k₁ = k₂`. -/
theorem iteratedPartial_finCongr {D k₁ k₂ : ℕ} (h : k₁ = k₂) (α : Fin k₂ → Fin D)
    (g : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial (α ∘ finCongr h) g x = iteratedPartial α g x := by subst h; rfl

/-- Congruence principle for `CurrentCoeff` across equal orders `i₁.1 = i₂.1`. -/
theorem currentCoeff_congr {D A P : ℕ} (c : CurrentCoeff D A P) (a : Fin A)
    {i₁ i₂ : Fin (P + 1)} (hi : i₁.1 = i₂.1) {μ₁ : Fin (i₁.1 + 1) → Fin D}
    {μ₂ : Fin (i₂.1 + 1) → Fin D} (hμ : μ₁ = μ₂ ∘ finCongr (by omega))
    (x : EuclideanSpace ℝ (Fin D)) : c a i₁ μ₁ x = c a i₂ μ₂ x := by
  have hi' : i₁ = i₂ := Fin.ext hi; subst hi'; exact congrArg (c a i₁ · x) hμ

private def eSnoc {D k : ℕ} : ((Fin k → Fin D) × Fin D) ≃ (Fin (k + 1) → Fin D) :=
  ⟨fun p ↦ Fin.snoc p.1 p.2, fun γ ↦ (Fin.init γ, γ (Fin.last k)),
   fun _ ↦ Prod.ext (by ext i; simp [Fin.init]) (by simp), Fin.snoc_init_self⟩

private def eCons {D k : ℕ} : (Fin D × (Fin k → Fin D)) ≃ (Fin (k + 1) → Fin D) :=
  ⟨fun p ↦ Fin.cons p.1 p.2, fun γ ↦ (γ 0, Fin.tail γ),
   fun _ ↦ Prod.ext (by simp) (by simp), Fin.cons_self_tail⟩

private theorem partialDeriv_univ {D : ℕ} {ι : Type*} [Fintype ι] (ν : Fin D)
    {F : ι → EuclideanSpace ℝ (Fin D) → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv ν (fun y ↦ ∑ i, F i y) x = ∑ i, partialDeriv ν (F i) x :=
  partialDeriv_sum ν Finset.univ fun i _ ↦ (hF i).differentiable (by simp) x

private theorem sum_range_restrict {n m : ℕ} (hmn : m ≤ n) (G : ℕ → ℝ) (F₁ : Fin n → ℝ)
    (F₂ : Fin m → ℝ) (h1 : ∀ k : Fin n, F₁ k = if k.1 < m then G k.1 else 0)
    (h2 : ∀ k : Fin m, F₂ k = G k.1) : (∑ k : Fin n, F₁ k) = ∑ k : Fin m, F₂ k := by
  rw [show (∑ k : Fin n, F₁ k) = ∑ k ∈ Finset.range n, if k < m then G k else 0 from by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ h1 k,
    show (∑ k : Fin m, F₂ k) = ∑ k ∈ Finset.range m, if k < m then G k else 0 from by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [h2 k, k.2]]
  exact (Finset.sum_subset (Finset.range_mono hmn) fun k _ hk ↦ by
    simp [show ¬k < m from fun h ↦ hk (Finset.mem_range.mpr h)]).symm

/-- Local parameter-derivative current expansion of maximal derivative order `P`:
`J^{μ_0}(x) = ∑_{a=1}^A ∑_{i=0}^P ∑_{α : Fin i → Fin D} j_a^{α μ_0}(x) ∂_α ε^a(x)`. -/
noncomputable def expandedCurrent {D A P : ℕ} (jCoeff : CurrentCoeff D A P)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ) (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ a : Fin A, ∑ i : Fin (P + 1), ∑ α : Fin i.1 → Fin D,
    jCoeff a i (Fin.snoc α μ₀) x * iteratedPartial α (ε a) x

/-- Pointwise evaluation equation for `expandedCurrent`. -/
theorem expandedCurrent_apply {D A P : ℕ} (jCoeff : CurrentCoeff D A P)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ) (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    expandedCurrent jCoeff ε μ₀ x = ∑ a : Fin A, ∑ i : Fin (P + 1),
      ∑ α : Fin i.1 → Fin D, jCoeff a i (Fin.snoc α μ₀) x * iteratedPartial α (ε a) x := rfl

/-- `expandedCurrent` is `C^∞` for smooth coefficients `jCoeff` and smooth parameters `ε`. -/
theorem contDiff_top_expandedCurrent {D A P : ℕ} {jCoeff : CurrentCoeff D A P}
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ)) (hε : ∀ a, ContDiff ℝ ∞ (ε a)) (μ₀ : Fin D) :
    ContDiff ℝ ∞ (expandedCurrent jCoeff ε μ₀) :=
  ContDiff.sum fun a _ ↦ ContDiff.sum fun i _ ↦ ContDiff.sum fun α _ ↦
    (hj a i (Fin.snoc α μ₀)).mul (contDiff_top_iteratedPartial α (hε a))

/-- Compactly supported gauge parameters produce a compactly supported `expandedCurrent`. -/
theorem hasCompactSupport_expandedCurrent {D A P : ℕ} (jCoeff : CurrentCoeff D A P)
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    (hε_supp : ∀ a, HasCompactSupport (ε a)) (μ₀ : Fin D) :
    HasCompactSupport (expandedCurrent jCoeff ε μ₀) := by
  rw [show expandedCurrent jCoeff ε μ₀ = ∑ a : Fin A, ∑ i : Fin (P + 1),
      ∑ α : Fin i.1 → Fin D,
        fun x ↦ jCoeff a i (Fin.snoc α μ₀) x * iteratedPartial α (ε a) x from by
    ext x; simp only [Finset.sum_apply, expandedCurrent_apply]]
  exact HasCompactSupport.finset_sum fun a _ ↦ HasCompactSupport.finset_sum fun i _ ↦
    HasCompactSupport.finset_sum fun α _ ↦
      (hasCompactSupport_iteratedPartial α (hε_supp a)).mul_left

/-- Single-step Leibniz update of an `ℕ`-indexed jet coefficient family under `partialDeriv ν`. -/
noncomputable def jetCoeffStep {D : ℕ} (ν : Fin D)
    (c : (k : ℕ) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (k : ℕ) (α : Fin k → Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  partialDeriv ν (c k α) x +
    match k, α with
    | 0, _ => 0
    | k' + 1, α => if α 0 = ν then c k' (Fin.tail α) x else 0

private theorem contDiff_top_jetCoeffStep {D : ℕ} (ν : Fin D)
    {c : (k : ℕ) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    (hc : ∀ k α, ContDiff ℝ ∞ (c k α)) (k : ℕ) (α : Fin k → Fin D) :
    ContDiff ℝ ∞ (jetCoeffStep ν c k α) := by
  refine (contDiff_top_partialDeriv ν (hc k α)).add ?_
  cases k with
  | zero => exact contDiff_const
  | succ k' => by_cases h : α 0 = ν <;> simp [h, hc, contDiff_const]

private theorem jetCoeffStep_cut {D Q : ℕ} (ν : Fin D)
    {c : (k : ℕ) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    (hcut : ∀ k, Q < k → ∀ α, c k α = 0) :
    ∀ k, Q + 1 < k → ∀ α, jetCoeffStep ν c k α = 0 := fun k hk α ↦ by
  cases k with
  | zero => omega
  | succ k' =>
    ext x; dsimp only [jetCoeffStep, Pi.zero_apply]
    rw [hcut (k' + 1) (by omega) α, partialDeriv_zero, zero_add]
    split_ifs with h
    · rw [hcut k' (by omega) (Fin.tail α)]; rfl
    · rfl

private theorem partialDeriv_jet_sum_eq_jetCoeffStep {D Q : ℕ} (ν : Fin D)
    {c : (k : ℕ) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {η : EuclideanSpace ℝ (Fin D) → ℝ} (hc : ∀ k α, ContDiff ℝ ∞ (c k α))
    (hcut : ∀ k, Q < k → ∀ α, c k α = 0) (hη : ContDiff ℝ ∞ η)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv ν (fun y ↦ ∑ k ∈ Finset.range (Q + 1), ∑ α : Fin k → Fin D,
        c k α y * iteratedPartial α η y) x =
      ∑ k ∈ Finset.range (Q + 2), ∑ α : Fin k → Fin D,
        jetCoeffStep ν c k α x * iteratedPartial α η x := by
  rw [partialDeriv_sum ν (Finset.range (Q + 1)) fun k _ ↦ (ContDiff.sum fun α _ ↦
    (hc k α).mul (contDiff_top_iteratedPartial α hη)).differentiable (by simp) x]
  have hterm : ∀ k : ℕ, partialDeriv ν (fun y ↦ ∑ α : Fin k → Fin D,
        c k α y * iteratedPartial α η y) x =
      (∑ α : Fin k → Fin D, partialDeriv ν (c k α) x * iteratedPartial α η x) +
      (∑ α : Fin k → Fin D, c k α x * iteratedPartial (Fin.cons ν α) η x) := fun k ↦ by
    rw [partialDeriv_univ ν fun α ↦ (hc k α).mul (contDiff_top_iteratedPartial α hη),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [partialDeriv_mul ν ((hc k α).differentiable (by simp) x)
      ((contDiff_top_iteratedPartial α hη).differentiable (by simp) x), iteratedPartial_cons]
  simp_rw [hterm, Finset.sum_add_distrib, jetCoeffStep, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ _ (Q + 1), show (∑ α : Fin (Q + 1) → Fin D,
        partialDeriv ν (c (Q + 1) α) x * iteratedPartial α η x) = 0 from
      Finset.sum_eq_zero fun α _ ↦ by
        rw [hcut (Q + 1) (Nat.lt_succ_self Q) α, partialDeriv_zero, zero_mul], add_zero]
  · rw [Finset.sum_range_succ' _ (Q + 1)]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Fintype.sum_equiv eCons _ _ fun _ ↦ rfl, Fintype.sum_prod_type,
      Finset.sum_eq_single ν (fun ν' _ hne ↦ by simp [eCons, hne])
        (fun h ↦ absurd (Finset.mem_univ ν) h)]
    simp [eCons]

/-- Iterated Leibniz update of an `ℕ`-indexed jet coefficient family under `iteratedPartial γ`. -/
noncomputable def jetCoeffIter {D : ℕ} :
    ∀ {r : ℕ}, (Fin r → Fin D) →
      ((k : ℕ) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ) →
      (k : ℕ) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ
  | 0, _, c => c
  | _ + 1, γ, c => jetCoeffStep (γ 0) (jetCoeffIter (Fin.tail γ) c)

private theorem contDiff_top_jetCoeffIter {D : ℕ} :
    ∀ {r : ℕ} (γ : Fin r → Fin D) {c : (k : ℕ) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ},
      (∀ k α, ContDiff ℝ ∞ (c k α)) → ∀ k α, ContDiff ℝ ∞ (jetCoeffIter γ c k α)
  | 0, _, _, hc, k, α => hc k α
  | _ + 1, γ, _, hc, k, α =>
    contDiff_top_jetCoeffStep (γ 0) (contDiff_top_jetCoeffIter (Fin.tail γ) hc) k α

private theorem jetCoeffIter_cut {D : ℕ} :
    ∀ {r Q : ℕ} (γ : Fin r → Fin D) {c : (k : ℕ) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ},
      (∀ k, Q < k → ∀ α, c k α = 0) → ∀ k, Q + r < k → ∀ α, jetCoeffIter γ c k α = 0
  | 0, _, _, _, hcut, k, hk, α => hcut k hk α
  | r + 1, Q, γ, _, hcut, k, hk, α =>
    jetCoeffStep_cut (γ 0) (jetCoeffIter_cut (Fin.tail γ) hcut) k (by omega) α

private theorem iteratedPartial_jet_sum_eq_jetCoeffIter {D : ℕ} :
    ∀ {r Q : ℕ} (γ : Fin r → Fin D) {c : (k : ℕ) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
      {η : EuclideanSpace ℝ (Fin D) → ℝ},
      (∀ k α, ContDiff ℝ ∞ (c k α)) → (∀ k, Q < k → ∀ α, c k α = 0) → ContDiff ℝ ∞ η →
      ∀ x : EuclideanSpace ℝ (Fin D),
        iteratedPartial γ (fun y ↦ ∑ k ∈ Finset.range (Q + 1), ∑ α : Fin k → Fin D,
          c k α y * iteratedPartial α η y) x =
        ∑ k ∈ Finset.range (Q + r + 1), ∑ α : Fin k → Fin D,
          jetCoeffIter γ c k α x * iteratedPartial α η x
  | 0, _, _, _, _, _, _, _, _ => rfl
  | r + 1, Q, γ, c, η, hc, hcut, hη, x => by
    change partialDeriv (γ 0) (iteratedPartial (Fin.tail γ) _) x = _
    rw [show iteratedPartial (Fin.tail γ) (fun y ↦ ∑ k ∈ Finset.range (Q + 1),
        ∑ α : Fin k → Fin D, c k α y * iteratedPartial α η y) =
        fun y ↦ ∑ k ∈ Finset.range (Q + r + 1), ∑ α : Fin k → Fin D,
          jetCoeffIter (Fin.tail γ) c k α y * iteratedPartial α η y from
      funext (iteratedPartial_jet_sum_eq_jetCoeffIter (Fin.tail γ) hc hcut hη)]
    exact partialDeriv_jet_sum_eq_jetCoeffStep (γ 0) (contDiff_top_jetCoeffIter (Fin.tail γ) hc)
      (jetCoeffIter_cut (Fin.tail γ) hcut) hη x

private theorem pull_ak_mul {D A P : ℕ} {X : Type*} [Fintype X]
    (c : X → Fin A → (k : Fin (P + 1)) → (Fin k.1 → Fin D) → ℝ)
    (E : Fin A → (k : Fin (P + 1)) → (Fin k.1 → Fin D) → ℝ) :
    (∑ x : X, ∑ a : Fin A, ∑ k : Fin (P + 1), ∑ γ : Fin k.1 → Fin D, c x a k γ * E a k γ) =
      ∑ a : Fin A, ∑ k : Fin (P + 1), ∑ γ : Fin k.1 → Fin D, (∑ x : X, c x a k γ) * E a k γ := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun γ _ ↦ (Finset.sum_mul _ _ _).symm

private theorem bVert_rearrange {D A P N n : ℕ}
    (w : (j : Fin (n + 1)) → (i : Fin (j.1 + 1)) → ℝ)
    (T : Fin N → (j : Fin (n + 1)) → (i : Fin (j.1 + 1)) →
      (Fin i.1 → Fin D) → (Fin (j.1 - i.1) → Fin D) → ℝ)
    (S : Fin N → (j : Fin (n + 1)) → (i : Fin (j.1 + 1)) →
      (Fin i.1 → Fin D) → (Fin (j.1 - i.1) → Fin D) →
      Fin A → (k : Fin (P + 1)) → (Fin k.1 → Fin D) → ℝ)
    (E : Fin A → (k : Fin (P + 1)) → (Fin k.1 → Fin D) → ℝ)
    (h : ∀ I j i α β, T I j i α β = ∑ a, ∑ k, ∑ γ, S I j i α β a k γ * E a k γ) :
    (∑ I : Fin N, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
      w j i * ∑ α : Fin i.1 → Fin D, ∑ β : Fin (j.1 - i.1) → Fin D, T I j i α β) =
      ∑ a, ∑ k, ∑ γ, (∑ I, ∑ j, ∑ i, w j i * ∑ α, ∑ β, S I j i α β a k γ) * E a k γ := by
  have h2 : ∀ I j i, (w j i * ∑ α, ∑ β, T I j i α β) =
      ∑ a, ∑ k, ∑ γ, (w j i * ∑ α, ∑ β, S I j i α β a k γ) * E a k γ := fun I j i ↦ by
    simp_rw [h I j i]
    rw [Finset.sum_congr rfl fun _ _ ↦ pull_ak_mul _ E, pull_ak_mul _ E, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ (mul_assoc _ _ _).symm
  simp_rw [h2]; rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ pull_ak_mul _ E]
  rw [Finset.sum_congr rfl fun _ _ ↦ pull_ak_mul _ E]; exact pull_ak_mul _ E

/-- Explicit summand jet coefficient tensor for `bVertJetCoeff` prior to symmetrization. -/
noncomputable def bVertSummandCoeff {D N A m n : ℕ}
    (L : JetFiber D N (n + 1) → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) (I : Fin N) (a : Fin A) (j : Fin (n + 1)) (i : Fin (j.1 + 1))
    (α : Fin i.1 → Fin D) (β : Fin (j.1 - i.1) → Fin D) (μ₀ : Fin D) :
    (k : ℕ) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ :=
  jetCoeffIter α fun k₁ γ₁ z ↦
    lagrangianJetPartial L I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      ((Fin.cons μ₀ (Fin.append α β)) ∘ finCongr (by
        have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
        change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega)) (jetProlongation φ z) *
    jetCoeffIter β (fun k₀ γ₀ w ↦
      if hk₀ : k₀ < m + 1 then f I a ⟨k₀, hk₀⟩ γ₀ w else 0) k₁ γ₁ z

/-- Explicit prefix-symmetric parameter-derivative jet coefficients for `boundaryCurrentBVert`
applied to `localSymmetryVariation f ε` for an `(n + 1)`-order Lagrangian (`P = m + n`). -/
noncomputable def bVertJetCoeff {D N A m n : ℕ}
    (L : JetFiber D N (n + 1) → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) : CurrentCoeff D A (m + n) :=
  fun a k μ x ↦ symmetrizeTensor (fun α : Fin k.1 → Fin D ↦
    ∑ I : Fin N, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
      (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
        ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
          bVertSummandCoeff L φ f I a j i β γ (μ (Fin.last k.1)) k.1 α x) (Fin.init μ)

/-- `bVertJetCoeff` is always prefix-symmetric in its first `k` indices. -/
theorem isPrefixSymmetric_bVertJetCoeff {D N A m n : ℕ}
    (L : JetFiber D N (n + 1) → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : SymCoeff D N A m) (a : Fin A) (k : Fin (m + n + 1)) (x : EuclideanSpace ℝ (Fin D)) :
    IsPrefixSymmetric (fun μ ↦ bVertJetCoeff L φ f a k μ x) := by
  intro σ μ ν; simp only [bVertJetCoeff, Fin.init_snoc, Fin.snoc_last]
  exact isTotallySymmetric_symmetrizeTensor _ σ μ

/-- `bVertJetCoeff` is `C^∞` in spacetime when `L`, `φ`, `f` are smooth. -/
theorem contDiff_top_bVertJetCoeff {D N A m n : ℕ}
    {L : JetFiber D N (n + 1) → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (a : Fin A) (k : Fin (m + n + 1)) (μ : Fin (k.1 + 1) → Fin D) :
    ContDiff ℝ ∞ (bVertJetCoeff L φ f a k μ) := by
  rw [show bVertJetCoeff L φ f a k μ = fun x ↦ ((Nat.factorial k.1 : ℝ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin k.1), ∑ I : Fin N, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            bVertSummandCoeff L φ f I a j i β γ (μ (Fin.last k.1)) k.1 (Fin.init μ ∘ σ) x from
    funext fun x ↦ symmetrizeTensor_apply _ (Fin.init μ)]
  exact contDiff_const.mul <| ContDiff.sum fun σ _ ↦ ContDiff.sum fun I _ ↦
    ContDiff.sum fun j _ ↦ ContDiff.sum fun i _ ↦ contDiff_const.mul <|
      ContDiff.sum fun β _ ↦ ContDiff.sum fun γ _ ↦
        contDiff_top_jetCoeffIter β (fun k₁ γ₁ ↦
          (contDiff_top_lagrangianJetPartial_comp hL hφ I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ _).mul
            (contDiff_top_jetCoeffIter γ (fun k₀ γ₀ ↦ by
              by_cases hk₀ : k₀ < m + 1
              · simp [hk₀, hf I a ⟨k₀, hk₀⟩ γ₀]
              · simp [hk₀, contDiff_const]) k₁ γ₁))
          k.1 (Fin.init μ ∘ σ)

private theorem bVert_single_expand {D N A m n : ℕ}
    {L : JetFiber D N (n + 1) → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ} (hε : ∀ a, ContDiff ℝ ∞ (ε a))
    (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) (I : Fin N) (j : Fin (n + 1)) (i : Fin (j.1 + 1))
    (α : Fin i.1 → Fin D) (β : Fin (j.1 - i.1) → Fin D) :
    iteratedPartial α (fun y ↦
      lagrangianJetPartial L I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        ((Fin.cons μ₀ (Fin.append α β)) ∘ finCongr (by
          have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
          change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega)) (jetProlongation φ y) *
      iteratedPartial β (localSymmetryVariation f ε I) y) x =
    ∑ a : Fin A, ∑ k : Fin (m + n + 1), ∑ γ : Fin k.1 → Fin D,
      bVertSummandCoeff L φ f I a j i α β μ₀ k.1 γ x * iteratedPartial γ (ε a) x := by
  let fPad : Fin A → (k₀ : ℕ) → (Fin k₀ → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun a k₀ γ₀ w ↦ if hk₀ : k₀ < m + 1 then f I a ⟨k₀, hk₀⟩ γ₀ w else 0
  have hfPad_cd : ∀ a k₀ γ₀, ContDiff ℝ ∞ (fPad a k₀ γ₀) := fun a k₀ γ₀ ↦ by
    by_cases hk₀ : k₀ < m + 1
    · simp only [fPad, hk₀, ↓reduceDIte]; exact hf I a ⟨k₀, hk₀⟩ γ₀
    · simp only [fPad, hk₀, ↓reduceDIte]; exact contDiff_const
  have hfPad_cut : ∀ a k₀, m < k₀ → ∀ γ₀, fPad a k₀ γ₀ = 0 := fun a k₀ hk₀ γ₀ ↦ by
    ext w; simp only [fPad, Pi.zero_apply, show ¬k₀ < m + 1 by omega, ↓reduceDIte]
  have hinner : (fun y ↦ lagrangianJetPartial L I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        ((Fin.cons μ₀ (Fin.append α β)) ∘ finCongr (by
          have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
          change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega)) (jetProlongation φ y) *
      iteratedPartial β (localSymmetryVariation f ε I) y) =
      fun y ↦ ∑ a : Fin A, ∑ k₁ ∈ Finset.range (m + (j.1 - i.1) + 1), ∑ γ₁ : Fin k₁ → Fin D,
        (lagrangianJetPartial L I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          ((Fin.cons μ₀ (Fin.append α β)) ∘ finCongr (by
            have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
            change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega)) (jetProlongation φ y) *
          jetCoeffIter β (fPad a) k₁ γ₁ y) * iteratedPartial γ₁ (ε a) y := by
    ext y
    have hvar : localSymmetryVariation f ε I = fun z ↦ ∑ a : Fin A,
        ∑ k₀ ∈ Finset.range (m + 1), ∑ γ₀ : Fin k₀ → Fin D,
          fPad a k₀ γ₀ z * iteratedPartial γ₀ (ε a) z := by
      ext z; rw [localSymmetryVariation_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k₀ _ ↦ by simp only [fPad, k₀.2, ↓reduceDIte]
    rw [hvar, iteratedPartial_sum β Finset.univ (fun a _ ↦ ContDiff.sum fun k₀ _ ↦
      ContDiff.sum fun γ₀ _ ↦ (hfPad_cd a k₀ γ₀).mul (contDiff_top_iteratedPartial γ₀ (hε a))) y,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [iteratedPartial_jet_sum_eq_jetCoeffIter β (hfPad_cd a) (hfPad_cut a) (hε a) y,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ₁ _ ↦ by ring
  rw [hinner, iteratedPartial_sum α Finset.univ (fun a _ ↦ ContDiff.sum fun k₁ _ ↦
    ContDiff.sum fun γ₁ _ ↦ ((contDiff_top_lagrangianJetPartial_comp hL hφ I
      ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ _).mul
      (contDiff_top_jetCoeffIter β (hfPad_cd a) k₁ γ₁)).mul
      (contDiff_top_iteratedPartial γ₁ (hε a))) x]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hprod_cut : ∀ k₁, m + (j.1 - i.1) < k₁ → ∀ γ₁,
      (fun y ↦ lagrangianJetPartial L I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        ((Fin.cons μ₀ (Fin.append α β)) ∘ finCongr (by
          have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
          change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega)) (jetProlongation φ y) *
        jetCoeffIter β (fPad a) k₁ γ₁ y) = 0 := fun k₁ hk₁ γ₁ ↦ by
    ext y; rw [jetCoeffIter_cut β (hfPad_cut a) k₁ hk₁ γ₁]; simp
  rw [iteratedPartial_jet_sum_eq_jetCoeffIter α (fun k₁ γ₁ ↦
    (contDiff_top_lagrangianJetPartial_comp hL hφ I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ _).mul
      (contDiff_top_jetCoeffIter β (hfPad_cd a) k₁ γ₁)) hprod_cut (hε a) x,
    ← Fin.sum_univ_eq_sum_range (n := m + (j.1 - i.1) + i.1 + 1)]
  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
  have hj : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
  exact (sum_range_restrict (by omega : m + (j.1 - i.1) + i.1 + 1 ≤ m + n + 1)
    (fun k ↦ if k < m + (j.1 - i.1) + i.1 + 1 then ∑ γ : Fin k → Fin D,
      bVertSummandCoeff L φ f I a j i α β μ₀ k γ x * iteratedPartial γ (ε a) x else 0)
    (fun k : Fin (m + n + 1) ↦ ∑ γ : Fin k.1 → Fin D,
      bVertSummandCoeff L φ f I a j i α β μ₀ k.1 γ x * iteratedPartial γ (ε a) x)
    (fun k : Fin (m + (j.1 - i.1) + i.1 + 1) ↦ ∑ γ : Fin k.1 → Fin D,
      bVertSummandCoeff L φ f I a j i α β μ₀ k.1 γ x * iteratedPartial γ (ε a) x)
    (fun k ↦ by
      split_ifs with hk
      · rfl
      · exact Finset.sum_eq_zero fun γ _ ↦ by
          dsimp only [bVertSummandCoeff]
          rw [jetCoeffIter_cut α hprod_cut k.1 (by omega) γ]; simp)
    (fun k ↦ by simp [k.2])).symm

/-- **Bridge from Section 2 to Section 3**: `B^{μ_0}_{vert}` evaluated at
`δφ = localSymmetryVariation f ε` equals `expandedCurrent (bVertJetCoeff L φ f) ε μ₀ x`. -/
theorem boundaryCurrentBVert_eq_expandedCurrent {D N A m n : ℕ}
    {L : JetFiber D N (n + 1) → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ} (hε : ∀ a, ContDiff ℝ ∞ (ε a))
    (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    boundaryCurrentBVert L φ (localSymmetryVariation f ε) μ₀ x =
      expandedCurrent (bVertJetCoeff L φ f) ε μ₀ x := by
  have hRe := bVert_rearrange
    (fun (j : Fin (n + 1)) (i : Fin (j.1 + 1)) ↦
      (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ))
    (fun I j i α β ↦ iteratedPartial α (fun y ↦
      lagrangianJetPartial L I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        ((Fin.cons μ₀ (Fin.append α β)) ∘ finCongr (by
          have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
          change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega)) (jetProlongation φ y) *
      iteratedPartial β (localSymmetryVariation f ε I) y) x)
    (fun I j i α β a (k : Fin (m + n + 1)) γ ↦
      bVertSummandCoeff L φ f I a j i α β μ₀ k.1 γ x)
    (fun a k γ ↦ iteratedPartial γ (ε a) x)
    (fun I j i α β ↦ bVert_single_expand hL hφ hf hε μ₀ x I j i α β)
  rw [boundaryCurrentBVert_apply, hRe, expandedCurrent_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sum_symmetrizeTensor_mul_of_isTotallySymmetric
    (fun γ ↦ ∑ I : Fin N, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
      (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
        ∑ α : Fin i.1 → Fin D, ∑ β : Fin (j.1 - i.1) → Fin D,
          bVertSummandCoeff L φ f I a j i α β μ₀ k.1 γ x)
    (fun γ ↦ iteratedPartial γ (ε a) x)
    (fun σ γ ↦ iteratedPartial_comp_perm γ σ (hε a) x)]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp only [bVertJetCoeff, Fin.init_snoc, Fin.snoc_last]

end Papers.arxiv_2508_10540
