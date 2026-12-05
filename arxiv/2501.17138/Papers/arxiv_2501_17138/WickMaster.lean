module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovani Peruzzo, "Useful trick to compute
   correlation functions of composite operators", arXiv:2501.17138 (v1),
   https://arxiv.org/abs/2501.17138. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Order.Partition.Pairing
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Pairing
public import PaperLib.Order.Partition.Pairing
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Combinatorial Wick-Contraction Proof of the Master Equation (Section 3)

Main declarations: `bPhiRel`, `IsConnectedBContraction`, `isConnectedBContraction_of_connected`,
`not_isConnectedBContraction_of_lt`, `isEmpty_isConnectedBContraction_of_lt`,
`card_isConnectedBContraction_two_zero`, `isConnectedBContractionPermEquiv`,
`card_isConnectedBContraction_eq_factorial`, `card_filter_isConnectedBContraction_eq_factorial`,
`bContractionWeight_eq_one`, `alphaExpansion`, `inv_factorial_mul_iteratedDeriv_alphaExpansion`,
`master_equation_from_wick`, under standard Lean axioms.
Source: Section 3 (lines 194–229, Figs. 1, 2, 5, 6) of `arXiv:2501.17138v1`.
-/

public section

namespace Papers.arxiv_2501_17138

open Finset Real
open scoped BigOperators Nat

/-! ### 1. Connected `B`-Contractions and `r!` Bijection -/

/-- Edge relation of the `B`-contraction + internal `φ`-adjacency graph on `Fin r ⊕ Fin k`. -/
def bPhiRel {r k : ℕ} (P : Finpartition (univ : Finset (Fin r ⊕ Fin k)))
    (phiAdj : Fin k → Fin k → Prop) (u v : Fin r ⊕ Fin k) : Prop :=
  v ∈ P.part u ∨ ∃ j₁ j₂ : Fin k, u = Sum.inr j₁ ∧ v = Sum.inr j₂ ∧ phiAdj j₁ j₂
theorem bPhiRel_def {r k : ℕ} (P : Finpartition (univ : Finset (Fin r ⊕ Fin k)))
    (phiAdj : Fin k → Fin k → Prop) : bPhiRel P phiAdj = fun u v ↦
      v ∈ P.part u ∨ ∃ j₁ j₂ : Fin k, u = Sum.inr j₁ ∧ v = Sum.inr j₂ ∧ phiAdj j₁ j₂ := by
  funext u v; rw [bPhiRel]
@[simp] theorem bPhiRel_apply {r k : ℕ} (P : Finpartition (univ : Finset (Fin r ⊕ Fin k)))
    (phiAdj : Fin k → Fin k → Prop) (u v : Fin r ⊕ Fin k) : bPhiRel P phiAdj u v ↔
      v ∈ P.part u ∨ ∃ j₁ j₂ : Fin k, u = Sum.inr j₁ ∧ v = Sum.inr j₂ ∧ phiAdj j₁ j₂ := by
  rw [bPhiRel]

/-- Connected `B`-contraction predicate: `P` is a pairing, every component contains an external
`B`-leg, and no two external `B`-legs pair directly (except `r = 2, k = 0`). -/
def IsConnectedBContraction {r k : ℕ} (phiAdj : Fin k → Fin k → Prop)
    (P : Finpartition (univ : Finset (Fin r ⊕ Fin k))) : Prop :=
  P.IsPairing ∧
    (∀ v : Fin r ⊕ Fin k, ∃ i : Fin r, Relation.EqvGen (bPhiRel P phiAdj) (Sum.inl i) v) ∧
    ((r = 2 ∧ k = 0) ∨ ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂)
theorem isConnectedBContraction_def {r k : ℕ} (phiAdj : Fin k → Fin k → Prop) :
    IsConnectedBContraction (r := r) (k := k) phiAdj = fun P ↦ P.IsPairing ∧
      (∀ v : Fin r ⊕ Fin k, ∃ i : Fin r, Relation.EqvGen (bPhiRel P phiAdj) (Sum.inl i) v) ∧
      ((r = 2 ∧ k = 0) ∨ ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂) := by
  funext P; rw [IsConnectedBContraction]
@[simp] theorem isConnectedBContraction_iff {r k : ℕ} (phiAdj : Fin k → Fin k → Prop)
    (P : Finpartition (univ : Finset (Fin r ⊕ Fin k))) :
    IsConnectedBContraction phiAdj P ↔ P.IsPairing ∧
      (∀ v : Fin r ⊕ Fin k, ∃ i : Fin r, Relation.EqvGen (bPhiRel P phiAdj) (Sum.inl i) v) ∧
      ((r = 2 ∧ k = 0) ∨ ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂) := by
  rw [IsConnectedBContraction]

private lemma eqvGen_mem_iff {α : Type*} (R : α → α → Prop) (S : Set α)
    (hS : ∀ a b, R a b → (a ∈ S ↔ b ∈ S)) {u v : α} (h : Relation.EqvGen R u v) :
    u ∈ S ↔ v ∈ S := by
  induction h with
  | rel a b hab => exact hS a b hab
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Single-component connectedness (`0 < r`) implies `IsConnectedBContraction`. -/
theorem isConnectedBContraction_of_connected {r k : ℕ} (hr : 0 < r)
    (phiAdj : Fin k → Fin k → Prop) {P : Finpartition (univ : Finset (Fin r ⊕ Fin k))}
    (hP : P.IsPairing) (hconn : ∀ u v, Relation.EqvGen (bPhiRel P phiAdj) u v) :
    IsConnectedBContraction phiAdj P := by
  refine ⟨hP, fun v ↦ ⟨⟨0, hr⟩, hconn _ v⟩, ?_⟩
  by_cases hne : ∃ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) ∧ i₁ ≠ i₂
  · left; rcases hne with ⟨i₁, i₂, hmem, hi⟩
    have hp2 : P.part (Sum.inl i₂) = {Sum.inl i₁, Sum.inl i₂} := by
      rw [hP.part_eq_pair (Sum.inl i₂), (hP.toPerfectMatching_apply_eq_iff _ _).mpr
        ⟨hmem, fun h ↦ hi (Sum.inl.inj h)⟩]; ext x; simp [or_comm]
    have hp1 : P.part (Sum.inl i₁) = {Sum.inl i₁, Sum.inl i₂} := by
      rw [P.part_eq_of_mem (P.part_mem.mpr (mem_univ _)) hmem, hp2]
    have hall : ∀ v : Fin r ⊕ Fin k, v = Sum.inl i₁ ∨ v = Sum.inl i₂ := fun v ↦ by
      refine (eqvGen_mem_iff _ {Sum.inl i₁, Sum.inl i₂} (fun a b hab ↦ ?_)
        (hconn (Sum.inl i₁) v)).mp (.inl rfl)
      rcases hab with hab | ⟨_, _, rfl, rfl, _⟩
      · constructor
        · rintro (rfl | rfl) <;> simpa [hp1, hp2] using hab
        · rw [Finpartition.mem_part_comm] at hab; rintro (rfl | rfl) <;> simpa [hp1, hp2] using hab
      · simp
    refine ⟨?_, by_contra fun hk0 ↦ by
      rcases hall (Sum.inr ⟨0, Nat.pos_of_ne_zero hk0⟩) with h | h <;> cases h⟩
    have hc : Fintype.card (Fin r) = #{i₁, i₂} := by
      rw [← card_univ]; congr 1; ext i; rcases hall (Sum.inl i) with h | h <;> simp [Sum.inl.inj h]
    rw [card_pair hi, Fintype.card_fin] at hc; exact hc
  · right; push Not at hne; exact hne

private lemma partnerInr_exists {r k : ℕ} {P : Finpartition (univ : Finset (Fin r ⊕ Fin k))}
    (hP : P.IsPairing) (hno : ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂)
    (i : Fin r) : ∃ j : Fin k, hP.toPerfectMatching.val (Sum.inl i) = Sum.inr j := by
  rcases h : hP.toPerfectMatching.val (Sum.inl i) with i' | j
  · have hm : Sum.inl i' ∈ P.part (Sum.inl i) := by rw [hP.part_eq_pair, ← h]; simp
    exact absurd (h.trans (congrArg Sum.inl (hno i' i hm))) (hP.toPerfectMatching.apply_ne _)
  · exact ⟨j, rfl⟩
private noncomputable def partnerInr {r k : ℕ}
    {P : Finpartition (univ : Finset (Fin r ⊕ Fin k))} (hP : P.IsPairing)
    (hno : ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂) (i : Fin r) : Fin k :=
  (partnerInr_exists hP hno i).choose
private lemma partnerInr_spec {r k : ℕ} {P : Finpartition (univ : Finset (Fin r ⊕ Fin k))}
    (hP : P.IsPairing) (hno : ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂)
    (i : Fin r) : hP.toPerfectMatching.val (Sum.inl i) = Sum.inr (partnerInr hP hno i) :=
  (partnerInr_exists hP hno i).choose_spec
private lemma partnerInr_injective {r k : ℕ} {P : Finpartition (univ : Finset (Fin r ⊕ Fin k))}
    (hP : P.IsPairing) (hno : ∀ i₁ i₂ : Fin r, Sum.inl i₁ ∈ P.part (Sum.inl i₂) → i₁ = i₂) :
    Function.Injective (partnerInr hP hno) := fun i₁ i₂ hij ↦ Sum.inl.inj <|
  hP.toPerfectMatching.val.injective <|
    (partnerInr_spec hP hno i₁).trans (hij ▸ (partnerInr_spec hP hno i₂).symm)

/-- For `k < r` (except `r = 2, k = 0`), no connected `B`-contraction pairing exists. -/
theorem not_isConnectedBContraction_of_lt {r k : ℕ} (hkr : k < r) (hnot : ¬ (r = 2 ∧ k = 0))
    (phiAdj : Fin k → Fin k → Prop) (P : Finpartition (univ : Finset (Fin r ⊕ Fin k))) :
    ¬ IsConnectedBContraction phiAdj P := by
  rintro ⟨hP, _, h20 | hno⟩
  · exact hnot h20
  · have hle := Fintype.card_le_of_injective _ (partnerInr_injective hP hno)
    simp only [Fintype.card_fin] at hle; omega

theorem isEmpty_isConnectedBContraction_of_lt {r k : ℕ} (hkr : k < r)
    (hnot : ¬ (r = 2 ∧ k = 0)) (phiAdj : Fin k → Fin k → Prop) :
    IsEmpty {P : Finpartition (univ : Finset (Fin r ⊕ Fin k)) //
      IsConnectedBContraction phiAdj P} :=
  ⟨fun ⟨P, hP⟩ ↦ not_isConnectedBContraction_of_lt hkr hnot phiAdj P hP⟩

/-- At `r = 2, k = 0`, there is a unique connected `B`-contraction pairing (bare propagator). -/
theorem card_isConnectedBContraction_two_zero (phiAdj : Fin 0 → Fin 0 → Prop) :
    Nat.card {P : Finpartition (univ : Finset (Fin 2 ⊕ Fin 0)) //
      IsConnectedBContraction phiAdj P} = 1 := by
  classical
  have hc : Fintype.card (TauCeti.PerfectMatching (Fin 2 ⊕ Fin 0)) = 1 := by
    rw [TauCeti.card_perfectMatching (Fin 2 ⊕ Fin 0) (m := 1) (by simp)]; decide
  let _ := (Fintype.card_eq_one_iff_nonempty_unique.mp hc).some
  let D : TauCeti.PerfectMatching (Fin 2 ⊕ Fin 0) := default
  let P₀ : {P : Finpartition (univ : Finset (Fin 2 ⊕ Fin 0)) //
      IsConnectedBContraction phiAdj P} :=
    ⟨D.toFinpartition, D.isPairing_toFinpartition,
      fun v ↦ match v with
        | .inl i => ⟨i, .refl _⟩
        | .inr j => j.elim0,
      .inl ⟨rfl, rfl⟩⟩
  let _ : Unique {P : Finpartition (univ : Finset (Fin 2 ⊕ Fin 0)) //
      IsConnectedBContraction phiAdj P} := ⟨⟨P₀⟩, fun ⟨P, hP⟩ ↦ Subtype.ext <| by
    have hsub : hP.1.toPerfectMatching = D := Subsingleton.elim _ _
    dsimp only [P₀]; rw [← hP.1.toFinpartition_toPerfectMatching, hsub]⟩
  exact Nat.card_unique

private def permToMatching {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    TauCeti.PerfectMatching (Fin r ⊕ Fin r) :=
  TauCeti.PerfectMatching.ofInvolutive
    (f := fun u ↦ match u with | Sum.inl i => Sum.inr (σ i) | Sum.inr j => Sum.inl (σ.symm j))
    (fun u ↦ by cases u <;> simp) (fun u ↦ by cases u <;> simp)
private lemma permToMatching_apply {r : ℕ} (σ : Equiv.Perm (Fin r)) (u : Fin r ⊕ Fin r) :
    (permToMatching σ).val u =
      match u with | Sum.inl i => Sum.inr (σ i) | Sum.inr j => Sum.inl (σ.symm j) :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ u
private lemma no_self_inl_of_perm {r : ℕ} (σ : Equiv.Perm (Fin r)) (i₁ i₂ : Fin r)
    (hm : Sum.inl i₁ ∈ (permToMatching σ).toFinpartition.part (Sum.inl i₂)) : i₁ = i₂ := by
  rw [(permToMatching σ).part_toFinpartition] at hm; simpa [permToMatching_apply] using hm

/-- At `k = r`, connected `B`-contractions of `Fin r ⊕ Fin r` biject with `Equiv.Perm (Fin r)`. -/
noncomputable def isConnectedBContractionPermEquiv (r : ℕ) (phiAdj : Fin r → Fin r → Prop) :
    {P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) //
      IsConnectedBContraction phiAdj P} ≃ Equiv.Perm (Fin r) where
  toFun P :=
    have hno := P.2.2.2.elim (fun ⟨_, hr0⟩ i₁ ↦ Fin.elim0 (hr0 ▸ i₁)) id
    Equiv.ofBijective (partnerInr P.2.1 hno)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨partnerInr_injective P.2.1 hno, rfl⟩)
  invFun σ :=
    ⟨(permToMatching σ).toFinpartition, (permToMatching σ).isPairing_toFinpartition, fun v ↦ by
      rcases v with i | j
      · exact ⟨i, .refl _⟩
      · exact ⟨σ.symm j, Relation.EqvGen.rel _ _ (.inl <| by
          rw [(permToMatching σ).part_toFinpartition]; simp [permToMatching_apply])⟩,
      .inr (no_self_inl_of_perm σ)⟩
  left_inv P := by
    apply Subtype.ext; dsimp only; have hP := P.2.1
    conv_rhs => rw [← hP.toFinpartition_toPerfectMatching]
    congr 1; apply Subtype.ext; ext u
    have hno := P.2.2.2.elim (fun ⟨_, hr0⟩ i₁ ↦ Fin.elim0 (hr0 ▸ i₁)) id
    rcases u with i | j
    · simp [permToMatching_apply, partnerInr_spec hP hno i]
    · simp only [permToMatching_apply]
      let fBij := Equiv.ofBijective (partnerInr hP hno)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨partnerInr_injective hP hno, rfl⟩)
      set i := fBij.symm j
      have hspec := partnerInr_spec hP hno i
      change hP.toPerfectMatching.val (Sum.inl i) = Sum.inr (fBij i) at hspec
      rw [fBij.apply_symm_apply] at hspec
      exact (hP.toPerfectMatching.apply_eq_of_apply_eq hspec).symm
  right_inv σ := Equiv.ext fun i ↦ by
    have hspec := partnerInr_spec (permToMatching σ).isPairing_toFinpartition
      (no_self_inl_of_perm σ) i
    rw [(permToMatching σ).toPerfectMatching_toFinpartition, permToMatching_apply] at hspec
    exact Sum.inr.inj hspec.symm

/-- At `k = r`, there are `r !` connected `B`-contraction pairings. -/
theorem card_isConnectedBContraction_eq_factorial (r : ℕ) (phiAdj : Fin r → Fin r → Prop) :
    Nat.card {P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) //
      IsConnectedBContraction phiAdj P} = Nat.factorial r := by
  rw [Nat.card_congr (isConnectedBContractionPermEquiv r phiAdj), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

theorem card_filter_isConnectedBContraction_eq_factorial (r : ℕ) (phiAdj : Fin r → Fin r → Prop)
    [DecidablePred (IsConnectedBContraction (r := r) (k := r) phiAdj)] :
    #(univ.filter fun P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) ↦
      IsConnectedBContraction phiAdj P) = Nat.factorial r := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_isConnectedBContraction_eq_factorial]

/-- Dividing the `r !` Wick `B`-contractions by the Taylor weight `r !` equals `1`. -/
theorem bContractionWeight_eq_one (r : ℕ) (phiAdj : Fin r → Fin r → Prop) :
    (Nat.factorial r : ℝ)⁻¹ * (Nat.card {P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) //
      IsConnectedBContraction phiAdj P} : ℝ) = 1 := by
  rw [card_isConnectedBContraction_eq_factorial]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))

/-! ### 2. `α`-Expansion and Master Equation (Eq. (228)) -/

/-- Truncated formal `α`-expansion `∑ k ≤ N, (k ! : ℝ)⁻¹ * α ^ k * corrTerm k`. -/
noncomputable def alphaExpansion (corrTerm : ℕ → ℝ) (N : ℕ) (α : ℝ) : ℝ :=
  ∑ k ∈ range (N + 1), (Nat.factorial k : ℝ)⁻¹ * α ^ k * corrTerm k
theorem alphaExpansion_def (corrTerm : ℕ → ℝ) (N : ℕ) : alphaExpansion corrTerm N =
    fun α ↦ ∑ k ∈ range (N + 1), (Nat.factorial k : ℝ)⁻¹ * α ^ k * corrTerm k := by
  funext α; rw [alphaExpansion]
@[simp] theorem alphaExpansion_apply (corrTerm : ℕ → ℝ) (N : ℕ) (α : ℝ) :
    alphaExpansion corrTerm N α =
      ∑ k ∈ range (N + 1), (Nat.factorial k : ℝ)⁻¹ * α ^ k * corrTerm k := by rw [alphaExpansion]

/-- Differentiating `alphaExpansion corrTerm N` `r` times at `α = 0` isolates the `k = r` term. -/
theorem inv_factorial_mul_iteratedDeriv_alphaExpansion (corrTerm : ℕ → ℝ) {r N : ℕ}
    (hrN : r ≤ N) :
    (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (alphaExpansion corrTerm N) 0 =
      (Nat.factorial r : ℝ)⁻¹ * corrTerm r := by
  have hsum : iteratedDeriv r (alphaExpansion corrTerm N) 0 = corrTerm r := by
    rw [show alphaExpansion corrTerm N = fun α ↦ ∑ k ∈ range (N + 1),
        ((Nat.factorial k : ℝ)⁻¹ * corrTerm k) * α ^ k from funext fun α ↦ by
      simp only [alphaExpansion_apply]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
    rw [iteratedDeriv_fun_sum (fun k _ ↦ by fun_prop), Finset.sum_eq_single r]
    · rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_pow, Nat.descFactorial_self,
        Nat.sub_self, pow_zero, mul_one]
      have hrf : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      field_simp
    · intro k _ hkr; rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_pow]
      rcases lt_or_gt_of_ne hkr with hlt | hgt
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
      · rw [zero_pow (Nat.sub_pos_of_lt hgt).ne']; simp
    · intro hr; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hrN)) hr
  rw [hsum]

/-- Master Equation (Eq. (228)): `(r !)⁻¹ ∂_α^r|_{α=0} ⟨B...B⟩ = obsCorr` with unit factor. -/
theorem master_equation_from_wick {r N : ℕ} (hrN : r ≤ N)
    (phiAdj : Fin r → Fin r → Prop) (corrTerm : ℕ → ℝ) (obsCorr : ℝ)
    (hkr : corrTerm r = (Nat.card {P : Finpartition (univ : Finset (Fin r ⊕ Fin r)) //
      IsConnectedBContraction phiAdj P} : ℝ) * obsCorr) :
    (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (alphaExpansion corrTerm N) 0 = obsCorr := by
  rw [inv_factorial_mul_iteratedDeriv_alphaExpansion corrTerm hrN, hkr, ← mul_assoc,
    bContractionWeight_eq_one, one_mul]

end Papers.arxiv_2501_17138
