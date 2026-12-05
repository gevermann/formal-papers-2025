module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Ghosh, Sathyawageeswar Subramanian,
   Wei Zhan, "Unconditional Pseudorandomness against Shallow Quantum Circuits",
   arXiv:2507.18796, https://arxiv.org/abs/2507.18796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18796.DesignsAndCircuits
public import Papers.arxiv_2507_18796.QuantumDefs

/-!
# Lightcones, backward contraction, and forward factorization for layered `QNC` circuits

This module defines backward and forward lightcones for `LayeredQNC` circuits, bounds their sizes
by `2 ^ d * |S|`, proves backward-lightcone trace-norm contraction, proves the forward-lightcone
product factorization (`eq:ac0`), and deduces the output min-entropy lower bound and zero-ancilla
uniformity when the non-ancilla input is maximally mixed.

## Main definitions

* `Papers.arxiv_2507_18796.QGateLayer.stepCone`: single-layer lightcone expansion.
* `Papers.arxiv_2507_18796.LayeredQNC.backLightcone`: backward lightcone of a depth-`d` circuit.
* `Papers.arxiv_2507_18796.LayeredQNC.fwdLightcone`: forward lightcone of a depth-`d` circuit.

## Main results

* `Papers.arxiv_2507_18796.traceNorm_reducedState_layeredQNC_le`: backward-lightcone contraction.
* `Papers.arxiv_2507_18796.qncFullOutputState_maxMixed_eq_embed`: forward factorization
  (`eq:ac0`).
* `Papers.arxiv_2507_18796.qncFullOutputDist_maxMixed_apply_le`: min-entropy lower bound.
* `Papers.arxiv_2507_18796.qncFullOutputDist_maxMixed_noAncilla`: zero-ancilla uniformity.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder ENNReal BigOperators

/-! ### Backward and forward lightcones of `LayeredQNC` circuits -/

/-- The finite set of qubit indices touched by a placed gate `g`. -/
def placedGateWireSet {m : ℕ} (g : Cslib.Quantum.PlacedGate m) : Finset (Fin m) :=
  Finset.univ.image g.wires

/-- Single-layer lightcone expansion: `S` together with all wires of every gate in layer `L` that
intersects `S`. -/
def QGateLayer.stepCone {m : ℕ} (L : QGateLayer m) (S : Finset (Fin m)) : Finset (Fin m) :=
  S ∪ (L.gates.filter fun g => ∃ i, g.wires i ∈ S).foldr
    (fun g acc => placedGateWireSet g ∪ acc) ∅

/-- `S ⊆ L.stepCone S`. -/
theorem QGateLayer.subset_stepCone {m : ℕ} (L : QGateLayer m) (S : Finset (Fin m)) :
    S ⊆ L.stepCone S :=
  Finset.subset_union_left

private theorem mem_foldr_union_iff {m : ℕ} (gs : List (Cslib.Quantum.PlacedGate m))
    (w : Fin m) :
    w ∈ gs.foldr (fun g acc => placedGateWireSet g ∪ acc) ∅ ↔
      ∃ g ∈ gs, w ∈ placedGateWireSet g := by
  induction gs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨g, hg, hw⟩)
      · exact ⟨hd, Or.inl rfl, h⟩
      · exact ⟨g, Or.inr hg, hw⟩
    · rintro ⟨g, rfl | hg, hw⟩
      · exact Or.inl hw
      · exact Or.inr ⟨g, hg, hw⟩

/-- Characterization of membership in `L.stepCone S`. -/
theorem QGateLayer.mem_stepCone_iff {m : ℕ} (L : QGateLayer m) (S : Finset (Fin m)) (w : Fin m) :
    w ∈ L.stepCone S ↔
      w ∈ S ∨ ∃ g ∈ L.gates, (∃ i, g.wires i ∈ S) ∧ (∃ j, g.wires j = w) := by
  rw [stepCone, Finset.mem_union, mem_foldr_union_iff]
  simp only [List.mem_filter, decide_eq_true_eq, placedGateWireSet, Finset.mem_image,
    Finset.mem_univ, true_and]
  tauto

/-- Every gate in layer `L` has either all wires inside `L.stepCone S` or all wires outside
`L.stepCone S` (in particular outside `S`). -/
theorem QGateLayer.gate_subset_or_disjoint_stepCone {m : ℕ} (L : QGateLayer m) (S : Finset (Fin m))
    {g : Cslib.Quantum.PlacedGate m} (hg : g ∈ L.gates) :
    (∀ i, g.wires i ∈ L.stepCone S) ∨ (∀ i, g.wires i ∉ S) := by
  by_cases h : ∃ i, g.wires i ∈ S
  · left
    intro j
    exact (L.mem_stepCone_iff S _).mpr (Or.inr ⟨g, hg, h, j, rfl⟩)
  · right
    push Not at h
    exact h

/-- Single-layer lightcone size bound: `#(L.stepCone S) ≤ 2 * #S`. -/
theorem QGateLayer.card_stepCone_le {m : ℕ} (L : QGateLayer m) (S : Finset (Fin m)) :
    (L.stepCone S).card ≤ 2 * S.card := by
  -- Every `w ∈ L.stepCone S \ S` comes from a gate `g` touching `S` at some `s ∈ S`.
  -- Since `L` has disjoint wires and arity ≤ 2, at most 1 new wire is added per `s ∈ S`.
  have hdiff : (L.stepCone S \ S).card ≤ S.card := by
    have hmap : ∀ w ∈ L.stepCone S \ S,
        ∃ s ∈ S, ∃ g ∈ L.gates, (∃ i, g.wires i = s) ∧ (∃ j, g.wires j = w) := by
      intro w hw
      have hmem := (Finset.mem_sdiff.mp hw).1
      have hnot := (Finset.mem_sdiff.mp hw).2
      rcases (L.mem_stepCone_iff S w).mp hmem with hS | ⟨g, hg, ⟨i, hi⟩, ⟨j, hj⟩⟩
      · exact absurd hS hnot
      · exact ⟨g.wires i, hi, g, hg, ⟨i, rfl⟩, ⟨j, hj⟩⟩
    classical
    choose f hfS g_of hg_mem hgi hgj using fun w : {w // w ∈ L.stepCone S \ S} => hmap w.1 w.2
    have hfinj : Function.Injective f := by
      intro w₁ w₂ hfeq
      apply Subtype.ext
      -- Both `g_of w₁` and `g_of w₂` touch `f w₁ = f w₂`, so by `L.disjoint_wires`, they are equal!
      have hg_eq : g_of w₁ = g_of w₂ := by
        obtain ⟨i₁, hi₁⟩ := hgi w₁
        obtain ⟨i₂, hi₂⟩ := hgi w₂
        by_contra hne
        rcases List.pairwise_iff_getElem.mp L.disjoint_wires with hpw
        obtain ⟨k₁, hk₁, heq₁⟩ := List.mem_iff_getElem.mp (hg_mem w₁)
        obtain ⟨k₂, hk₂, heq₂⟩ := List.mem_iff_getElem.mp (hg_mem w₂)
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · have hdisj := hpw k₁ k₂ hk₁ hk₂ hlt
          rw [heq₁, heq₂] at hdisj
          exact hdisj i₁ i₂ (hi₁.trans (hfeq.trans hi₂.symm))
        · exact hne (heq₁.symm.trans heq₂)
        · have hdisj := hpw k₂ k₁ hk₂ hk₁ hgt
          rw [heq₁, heq₂] at hdisj
          exact hdisj i₂ i₁ (hi₂.trans (hfeq.symm.trans hi₁.symm))
      -- Now `g = g_of w₁` has arity ≤ 2, touches `f w₁ ∈ S`, and touches `w₁, w₂ ∉ S`, so `w₁ =
      -- w₂`.
      obtain ⟨i₁, hi₁⟩ := hgi w₁
      obtain ⟨j₁, hj₁⟩ := hgj w₁
      have hj₂_ex : ∃ j : Fin (g_of w₁).arity, (g_of w₁).wires j = w₂.1 := hg_eq ▸ hgj w₂
      obtain ⟨j₂, hj₂⟩ := hj₂_ex
      have har := L.arity_le_two (g_of w₁) (hg_mem w₁)
      have hne1 : j₁ ≠ i₁ := fun h =>
        (Finset.mem_sdiff.mp w₁.2).2 (hj₁ ▸ h ▸ hi₁.symm ▸ hfS w₁)
      have hne2 : j₂ ≠ i₁ := fun h =>
        (Finset.mem_sdiff.mp w₂.2).2 (hj₂ ▸ h ▸ hi₁.symm ▸ hfS w₁)
      have hj12 : j₁ = j₂ := by omega
      exact hj₁.symm.trans (hj12 ▸ hj₂)
    have hc := Fintype.card_le_of_injective (fun w => (⟨f w, hfS w⟩ : {s // s ∈ S}))
      (fun a b h => hfinj (congrArg Subtype.val h))
    simpa only [Fintype.card_coe] using hc
  have hcard := Finset.card_sdiff_add_card_eq_card (L.subset_stepCone S)
  omega

/-- **Backward lightcone** of an output register `O` through a depth-`d` layered `QNC` circuit:
computed from the last layer back to layer `0`. -/
def LayeredQNC.backLightcone {m : ℕ} : ∀ {d : ℕ}, LayeredQNC m d → Finset (Fin m) → Finset (Fin m)
  | 0, _, O => O
  | d + 1, C, O =>
    LayeredQNC.backLightcone (fun l : Fin d => C l.castSucc) ((C (Fin.last d)).stepCone O)

/-- **Forward lightcone** of an input/ancilla register `A` through a depth-`d` layered `QNC`
circuit: computed from layer `0` forward to layer `d - 1`. -/
def LayeredQNC.fwdLightcone {m : ℕ} : ∀ {d : ℕ}, LayeredQNC m d → Finset (Fin m) → Finset (Fin m)
  | 0, _, A => A
  | d + 1, C, A =>
    (C (Fin.last d)).stepCone (LayeredQNC.fwdLightcone (fun l : Fin d => C l.castSucc) A)

/-- Backward lightcone size bound: `#(C.backLightcone O) ≤ 2^d * #O`. -/
theorem LayeredQNC.card_backLightcone_le {m : ℕ} :
    ∀ {d : ℕ} (C : LayeredQNC m d) (O : Finset (Fin m)),
      (C.backLightcone O).card ≤ 2 ^ d * O.card
  | 0, _, O => by simp [backLightcone]
  | d + 1, C, O => by
    simp only [backLightcone, pow_succ]
    calc
      (backLightcone (fun l : Fin d => C l.castSucc) ((C (Fin.last d)).stepCone O)).card
          ≤ 2 ^ d * ((C (Fin.last d)).stepCone O).card := card_backLightcone_le _ _
      _ ≤ 2 ^ d * (2 * O.card) := Nat.mul_le_mul_left _ ((C (Fin.last d)).card_stepCone_le O)
      _ = 2 ^ d * 2 * O.card := by ring

/-- Forward lightcone size bound: `#(C.fwdLightcone A) ≤ 2^d * #A`. -/
theorem LayeredQNC.card_fwdLightcone_le {m : ℕ} :
    ∀ {d : ℕ} (C : LayeredQNC m d) (A : Finset (Fin m)),
      (C.fwdLightcone A).card ≤ 2 ^ d * A.card
  | 0, _, A => by simp [fwdLightcone]
  | d + 1, C, A => by
    simp only [fwdLightcone, pow_succ']
    calc
      ((C (Fin.last d)).stepCone (fwdLightcone (fun l : Fin d => C l.castSucc) A)).card
          ≤ 2 * (fwdLightcone (fun l : Fin d => C l.castSucc) A).card :=
        (C (Fin.last d)).card_stepCone_le _
      _ ≤ 2 * (2 ^ d * A.card) := Nat.mul_le_mul_left _ (card_fwdLightcone_le _ _)
      _ = 2 * 2 ^ d * A.card := by ring

/-! ### Gate-level commutation, backward lightcone contraction, and forward factorization -/

/-- A placed gate whose wires all lie outside `S` preserves `reducedState S`. -/
private theorem reducedState_conj_placedGate_disjoint {m : ℕ} (S : Finset (Fin m))
    (g : Cslib.Quantum.PlacedGate m) (hdisj : ∀ i, g.wires i ∉ S)
    (X : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    reducedState S ((g.matrix : Matrix _ _ ℂ) * X * (g.matrix : Matrix _ _ ℂ)ᴴ) =
      reducedState S X := by
  let e := qubitSplitEquiv S
  -- On `S × Sᶜ`, `g.matrix` is `1_S ⊗ U_R` for a unitary `U_R` on `Sᶜ`.
  let UR : Matrix ({j : Fin m // j ∉ S} → Bool) ({j : Fin m // j ∉ S} → Bool) ℂ :=
    Matrix.of fun b₁ b₂ =>
      if ∀ j : {j : Fin m // j ∉ S}, (¬ ∃ i, g.wires i = j.1) → b₁ j = b₂ j then
        (g.gate : Matrix _ _ ℂ) (fun i => b₁ ⟨g.wires i, hdisj i⟩) (fun i => b₂ ⟨g.wires i,
          hdisj i⟩)
      else 0
  have hgate : ∀ a₁ a₂ b₁ b₂,
      (g.matrix : Matrix _ _ ℂ) (e.symm (a₁, b₁)) (e.symm (a₂, b₂)) =
        if a₁ = a₂ then UR b₁ b₂ else 0 := fun a₁ a₂ b₁ b₂ => by
    rw [Cslib.Quantum.PlacedGate.matrix_apply]
    have hcond : (∀ j : Fin m, (¬ ∃ i, g.wires i = j) →
          e.symm (a₁, b₁) j = e.symm (a₂, b₂) j) ↔
        a₁ = a₂ ∧ (∀ j : {j : Fin m // j ∉ S}, (¬ ∃ i, g.wires i = j.1) → b₁ j = b₂ j) := by
      constructor
      · intro h
        refine ⟨funext fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ hnot => ?_⟩
        · have hnot : ¬ ∃ i, g.wires i = j := fun ⟨i, hi⟩ => hdisj i (hi.symm ▸ hj)
          simpa [e, hj] using h j hnot
        · simpa [e, hj] using h j hnot
      · rintro ⟨ha, hb⟩ j hnot
        by_cases hj : j ∈ S
        · simp [e, hj, ha]
        · simpa [e, hj] using hb ⟨j, hj⟩ hnot
    have h1 : e.symm (a₁, b₁) ∘ g.wires = fun i => b₁ ⟨g.wires i, hdisj i⟩ :=
      funext fun i => by simp [e, hdisj i]
    have h2 : e.symm (a₂, b₂) ∘ g.wires = fun i => b₂ ⟨g.wires i, hdisj i⟩ :=
      funext fun i => by simp [e, hdisj i]
    rw [if_congr hcond (by rw [h1, h2]) rfl]
    simp only [UR, Matrix.of_apply]
    split_ifs <;> simp_all
  have hUR_unit : URᴴ * UR = 1 := by
    have hgU := Matrix.mem_unitaryGroup_iff'.mp g.matrix.2
    ext b₁ b₂
    have h0 := congrArg (fun M : Matrix _ _ ℂ => M (e.symm (fun _ => false, b₁))
      (e.symm (fun _ => false, b₂))) hgU
    simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h0
    rw [← e.symm.sum_comp, Fintype.sum_prod_type] at h0
    have hlhs : ∑ a, ∑ b, star ((g.matrix : Matrix _ _ ℂ) (e.symm (a, b))
          (e.symm (fun _ => false, b₁))) *
        (g.matrix : Matrix _ _ ℂ) (e.symm (a, b)) (e.symm (fun _ => false, b₂)) =
        (URᴴ * UR) b₁ b₂ := by
      simp_rw [hgate]
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp [Matrix.mul_apply, conjTranspose_apply]
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs] at h0
    simpa [Matrix.one_apply, e.symm.injective.eq_iff] using h0
  ext a₁ a₂
  simp only [reducedState_apply, Matrix.mul_apply, conjTranspose_apply]
  have h1 : ∀ b, ∑ y : Fin m → Bool,
      (∑ x : Fin m → Bool, (g.matrix : Matrix _ _ ℂ) (e.symm (a₁, b)) x * X x y) *
        star ((g.matrix : Matrix _ _ ℂ) (e.symm (a₂, b)) y) =
      ∑ b₁, ∑ b₂, (UR b b₁ * star (UR b b₂)) * X (e.symm (a₁, b₁)) (e.symm (a₂, b₂)) := by
    intro b
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ x₂ y₂,
        (∑ x : Fin m → Bool, (g.matrix : Matrix _ _ ℂ) (e.symm (a₁, b)) x * X x (e.symm (x₂, y₂))) =
        ∑ b₁, UR b b₁ * X (e.symm (a₁, b₁)) (e.symm (x₂, y₂)) := fun x₂ y₂ => by
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      simp_rw [hgate]
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro a' _ ha'; simp [Ne.symm ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, hgate]
    rw [Finset.sum_eq_single a₂]
    · simp only [↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
    · intro a' _ ha'; simp [Ne.symm ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  change ∑ b, _ = _
  rw [Finset.sum_congr rfl fun b _ => h1 b]
  rw [Finset.sum_comm]
  trans (∑ b₁, ∑ b₂, (∑ b, UR b b₁ * star (UR b b₂)) * X (e.symm (a₁, b₁)) (e.symm (a₂, b₂)))
  · refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.sum_mul]
  · have horth : ∀ b₁ b₂, ∑ b, UR b b₁ * star (UR b b₂) = if b₂ = b₁ then 1 else 0 :=
    fun b₁ b₂ => by
      have h := congrArg (fun M : Matrix _ _ ℂ => M b₂ b₁) hUR_unit
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun b _ => mul_comm _ _
    simp_rw [horth]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_eq_single b₁]
    · simp [e]
    · intro b₂ _ hb₂; simp [hb₂]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- A placed gate whose wires all lie inside `S` induces a unitary matrix on `S` that commutes
with `reducedState S`. -/
private theorem exists_unitary_reducedState_conj_placedGate_subset {m : ℕ} (S : Finset (Fin m))
    (g : Cslib.Quantum.PlacedGate m) (hsub : ∀ i, g.wires i ∈ S) :
    ∃ U : Matrix.unitaryGroup ({j : Fin m // j ∈ S} → Bool) ℂ,
      ∀ X : Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
        reducedState S ((g.matrix : Matrix _ _ ℂ) * X * (g.matrix : Matrix _ _ ℂ)ᴴ) =
          (U : Matrix _ _ ℂ) * reducedState S X * (U : Matrix _ _ ℂ)ᴴ := by
  let e := qubitSplitEquiv S
  let UL : Matrix ({j : Fin m // j ∈ S} → Bool) ({j : Fin m // j ∈ S} → Bool) ℂ :=
    Matrix.of fun a₁ a₂ =>
      if ∀ j : {j : Fin m // j ∈ S}, (¬ ∃ i, g.wires i = j.1) → a₁ j = a₂ j then
        (g.gate : Matrix _ _ ℂ) (fun i => a₁ ⟨g.wires i, hsub i⟩) (fun i => a₂ ⟨g.wires i, hsub i⟩)
      else 0
  have hgate : ∀ a₁ a₂ b₁ b₂,
      (g.matrix : Matrix _ _ ℂ) (e.symm (a₁, b₁)) (e.symm (a₂, b₂)) =
        if b₁ = b₂ then UL a₁ a₂ else 0 := fun a₁ a₂ b₁ b₂ => by
    rw [Cslib.Quantum.PlacedGate.matrix_apply]
    have hcond : (∀ j : Fin m, (¬ ∃ i, g.wires i = j) →
          e.symm (a₁, b₁) j = e.symm (a₂, b₂) j) ↔
        b₁ = b₂ ∧ (∀ j : {j : Fin m // j ∈ S}, (¬ ∃ i, g.wires i = j.1) → a₁ j = a₂ j) := by
      constructor
      · intro h
        refine ⟨funext fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ hnot => ?_⟩
        · have hnot : ¬ ∃ i, g.wires i = j := fun ⟨i, hi⟩ => hj (hi.symm ▸ hsub i)
          simpa [e, hj] using h j hnot
        · simpa [e, hj] using h j hnot
      · rintro ⟨hb, ha⟩ j hnot
        by_cases hj : j ∈ S
        · simpa [e, hj] using ha ⟨j, hj⟩ hnot
        · simp [e, hj, hb]
    have h1 : e.symm (a₁, b₁) ∘ g.wires = fun i => a₁ ⟨g.wires i, hsub i⟩ :=
      funext fun i => by simp [e, hsub i]
    have h2 : e.symm (a₂, b₂) ∘ g.wires = fun i => a₂ ⟨g.wires i, hsub i⟩ :=
      funext fun i => by simp [e, hsub i]
    rw [if_congr hcond (by rw [h1, h2]) rfl]
    simp only [UL, Matrix.of_apply]
    split_ifs <;> simp_all
  have hUL_unit : UL ∈ Matrix.unitaryGroup ({j : Fin m // j ∈ S} → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hgU := Matrix.mem_unitaryGroup_iff'.mp g.matrix.2
    ext a₁ a₂
    have h0 := congrArg (fun M : Matrix _ _ ℂ => M (e.symm (a₁, fun _ => false))
      (e.symm (a₂, fun _ => false))) hgU
    simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h0
    rw [← e.symm.sum_comp, Fintype.sum_prod_type] at h0
    have hlhs : ∑ a, ∑ b, star ((g.matrix : Matrix _ _ ℂ) (e.symm (a, b))
          (e.symm (a₁, fun _ => false))) *
        (g.matrix : Matrix _ _ ℂ) (e.symm (a, b)) (e.symm (a₂, fun _ => false)) =
        (ULᴴ * UL) a₁ a₂ := by
      simp_rw [hgate]
      trans (∑ a, star (UL a a₁) * UL a a₂)
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (fun _ => false)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [Matrix.mul_apply, conjTranspose_apply]
    rw [hlhs] at h0
    simpa [star_eq_conjTranspose, Matrix.one_apply, e.symm.injective.eq_iff] using h0
  refine ⟨⟨UL, hUL_unit⟩, fun X => ?_⟩
  ext a₁ a₂
  simp only [reducedState_apply, Matrix.mul_apply, conjTranspose_apply]
  have h1 : ∀ b, ∑ y : Fin m → Bool,
      (∑ x : Fin m → Bool, (g.matrix : Matrix _ _ ℂ) (e.symm (a₁, b)) x * X x y) *
        star ((g.matrix : Matrix _ _ ℂ) (e.symm (a₂, b)) y) =
      ∑ x₁, ∑ x₂, (UL a₁ x₁ * X (e.symm (x₁, b)) (e.symm (x₂, b))) * star (UL a₂ x₂) := by
    intro b
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ x₂ y₂,
        (∑ x : Fin m → Bool, (g.matrix : Matrix _ _ ℂ) (e.symm (a₁, b)) x * X x (e.symm (x₂, y₂))) =
        ∑ x₁, UL a₁ x₁ * X (e.symm (x₁, b)) (e.symm (x₂, y₂)) := fun x₂ y₂ => by
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      simp_rw [hgate]
      trans (∑ x₁, UL a₁ x₁ * X (e.symm (x₁, b)) (e.symm (x₂, y₂)))
      · refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rfl
    simp_rw [hinner, hgate]
    trans (∑ x₂, ∑ x₁, (UL a₁ x₁ * X (e.symm (x₁, b)) (e.symm (x₂, b))) * star (UL a₂ x₂))
    · refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_eq_single b]
      · simp [Finset.sum_mul]
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_comm
  change ∑ b, _ = _
  rw [Finset.sum_congr rfl fun b _ => h1 b]
  rw [Finset.sum_comm]
  trans (∑ x₁, ∑ x₂, (UL a₁ x₁ * ∑ b, X (e.symm (x₁, b)) (e.symm (x₂, b))) * star (UL a₂ x₂))
  · refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_mul]

/-- Two placed gates on disjoint wires have commuting matrices. -/
private theorem placedGate_matrix_comm {m : ℕ} (g₁ g₂ : Cslib.Quantum.PlacedGate m)
    (hdisj : ∀ i j, g₁.wires i ≠ g₂.wires j) :
    (g₁.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
        (g₂.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
      (g₂.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
        (g₁.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
  ext x y
  simp only [Matrix.mul_apply, Cslib.Quantum.PlacedGate.matrix_apply]
  -- On both sides, `z` is uniquely forced on every wire not in `g₁` (resp. `g₂`).
  let zL : Fin m → Bool := fun w => if ∃ j, g₂.wires j = w then x w else y w
  let zR : Fin m → Bool := fun w => if ∃ i, g₁.wires i = w then x w else y w
  have hcond_iff : (∀ w : Fin m, (¬ ∃ i, g₁.wires i = w) → (¬ ∃ j, g₂.wires j = w) → x w = y w) ↔
      (∀ w : Fin m, (¬ ∃ i, g₁.wires i = w) → x w = zL w) ∧
      (∀ w : Fin m, (¬ ∃ j, g₂.wires j = w) → zL w = y w) := by
    constructor
    · intro h
      refine ⟨fun w hw1 => ?_, fun w hw2 => ?_⟩
      · dsimp only [zL]; split_ifs with hw2
        · rfl
        · exact h w hw1 hw2
      · dsimp only [zL]; simp [hw2]
    · rintro ⟨h1, h2⟩ w hw1 hw2
      exact (h1 w hw1).trans (h2 w hw2)
  have hcond_iffR : (∀ w : Fin m, (¬ ∃ i, g₁.wires i = w) → (¬ ∃ j, g₂.wires j = w) → x w = y w) ↔
      (∀ w : Fin m, (¬ ∃ j, g₂.wires j = w) → x w = zR w) ∧
      (∀ w : Fin m, (¬ ∃ i, g₁.wires i = w) → zR w = y w) := by
    constructor
    · intro h
      refine ⟨fun w hw2 => ?_, fun w hw1 => ?_⟩
      · dsimp only [zR]; split_ifs with hw1
        · rfl
        · exact h w hw1 hw2
      · dsimp only [zR]; simp [hw1]
    · rintro ⟨h1, h2⟩ w hw1 hw2
      exact (h1 w hw2).trans (h2 w hw1)
  rw [Finset.sum_eq_single zL, Finset.sum_eq_single zR]
  · have h1L : zL ∘ g₁.wires = y ∘ g₁.wires := funext fun i => by
      simp only [Function.comp_apply, zL, ite_eq_right_iff]
      rintro ⟨j, hj⟩; exact absurd hj.symm (hdisj i j)
    have h2L : zL ∘ g₂.wires = x ∘ g₂.wires := funext fun j => by
      simp only [Function.comp_apply, zL, ite_eq_left_iff]
      intro h; exact absurd ⟨j, rfl⟩ h
    have h1R : zR ∘ g₁.wires = x ∘ g₁.wires := funext fun i => by
      simp only [Function.comp_apply, zR, ite_eq_left_iff]
      intro h; exact absurd ⟨i, rfl⟩ h
    have h2R : zR ∘ g₂.wires = y ∘ g₂.wires := funext fun j => by
      simp only [Function.comp_apply, zR, ite_eq_right_iff]
      rintro ⟨i, hi⟩; exact absurd hi (hdisj i j)
    by_cases hboth : ∀ w : Fin m, (¬ ∃ i, g₁.wires i = w) → (¬ ∃ j, g₂.wires j = w) → x w = y w
    · obtain ⟨hL1, hL2⟩ := hcond_iff.mp hboth
      obtain ⟨hR1, hR2⟩ := hcond_iffR.mp hboth
      rw [ite_eq_left hL1, ite_eq_left hL2, ite_eq_left hR1, ite_eq_left hR2,
        h1L, h2L, h1R, h2R, mul_comm]
    · have hnotL : ¬ ((∀ w, (¬ ∃ i, g₁.wires i = w) → x w = zL w) ∧
          (∀ w, (¬ ∃ j, g₂.wires j = w) → zL w = y w)) := mt hcond_iff.mpr hboth
      have hnotR : ¬ ((∀ w, (¬ ∃ j, g₂.wires j = w) → x w = zR w) ∧
          (∀ w, (¬ ∃ i, g₁.wires i = w) → zR w = y w)) := mt hcond_iffR.mpr hboth
      by_cases h1 : ∀ j : Fin m, (¬ ∃ i, g₁.wires i = j) → x j = zL j
      · have h2 : ¬ ∀ j : Fin m, (¬ ∃ i, g₂.wires i = j) → zL j = y j := fun h2 => hnotL ⟨h1, h2⟩
        by_cases h3 : ∀ j : Fin m, (¬ ∃ i, g₂.wires i = j) → x j = zR j
        · have h4 : ¬ ∀ j : Fin m, (¬ ∃ i, g₁.wires i = j) → zR j = y j :=
            fun h4 => hnotR ⟨h3, h4⟩
          rw [ite_eq_right h2, ite_eq_right h4, mul_zero, mul_zero]
        · rw [ite_eq_right h2, ite_eq_right h3, mul_zero, zero_mul]
      · by_cases h3 : ∀ j : Fin m, (¬ ∃ i, g₂.wires i = j) → x j = zR j
        · have h4 : ¬ ∀ j : Fin m, (¬ ∃ i, g₁.wires i = j) → zR j = y j :=
            fun h4 => hnotR ⟨h3, h4⟩
          rw [ite_eq_right h1, ite_eq_right h4, zero_mul, mul_zero]
        · rw [ite_eq_right h1, ite_eq_right h3, zero_mul, zero_mul]
  · intro z _ hz
    split_ifs with h1 h2
    · exfalso; apply hz; funext w
      dsimp only [zR]
      split_ifs with hw1
      · obtain ⟨i, rfl⟩ := hw1
        exact (h1 (g₁.wires i) fun ⟨j, hj⟩ => hdisj i j hj.symm).symm
      · exact h2 w hw1
    · simp
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    split_ifs with h1 h2
    · exfalso; apply hz; funext w
      dsimp only [zL]
      split_ifs with hw2
      · obtain ⟨j, rfl⟩ := hw2
        exact (h1 (g₂.wires j) fun ⟨i, hi⟩ => hdisj i j hi).symm
      · exact h2 w hw2
    · simp
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Single-layer trace-norm contraction:
`‖reducedState S (L.unitary * Δ * L.unitaryᴴ)‖₁ ≤ ‖reducedState (L.stepCone S) Δ‖₁`. -/
private theorem traceNorm_reducedState_layer_le {m : ℕ} (L : QGateLayer m) (S : Finset (Fin m))
    (Δ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    (reducedState S ((Cslib.Quantum.Circuit.matrix L.gates : Matrix _ _ ℂ) * Δ *
        (Cslib.Quantum.Circuit.matrix L.gates : Matrix _ _ ℂ)ᴴ)).traceNorm ≤
      (reducedState (L.stepCone S) Δ).traceNorm := by
  -- Prove by induction on a gate list `gs` where every gate is either inside `S'` or disjoint
  -- from `S`, and all gates in `gs` have pairwise disjoint wires.
  have hgen : ∀ (gs : List (Cslib.Quantum.PlacedGate m)),
      gs.Pairwise (fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j) →
      (∀ g ∈ gs, (∀ i, g.wires i ∈ L.stepCone S) ∨ (∀ i, g.wires i ∉ S)) →
      ∀ (X : Matrix (Fin m → Bool) (Fin m → Bool) ℂ),
        (reducedState S ((Cslib.Quantum.Circuit.matrix gs : Matrix _ _ ℂ) * X *
            (Cslib.Quantum.Circuit.matrix gs : Matrix _ _ ℂ)ᴴ)).traceNorm ≤
          (reducedState (L.stepCone S) X).traceNorm := by
    -- Partition `gs` into `gs_out` (disjoint from `S`) and `gs_in` (inside `L.stepCone S`).
    intro gs hpw hall X
    let isIn : Cslib.Quantum.PlacedGate m → Bool := fun g =>
      decide (∀ i, g.wires i ∈ L.stepCone S)
    let gsIn := gs.filter isIn
    let gsOut := gs.filter (fun g => !isIn g)
    have hsplit : (Cslib.Quantum.Circuit.matrix gs : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
        (Cslib.Quantum.Circuit.matrix gsOut : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
          (Cslib.Quantum.Circuit.matrix gsIn : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
      -- Prove by induction on `gs` using `placedGate_matrix_comm`.
      induction gs with
      | nil => simp [gsIn, gsOut]
      | cons g tl ih =>
        obtain ⟨hg_tl, hpw_tl⟩ := List.pairwise_cons.mp hpw
        have htl := ih hpw_tl (fun g' hg' => hall g' (List.mem_cons_of_mem g hg'))
        have hcomm_list : ∀ (l : List (Cslib.Quantum.PlacedGate m)),
            (∀ g' ∈ l, ∀ i j, g.wires i ≠ g'.wires j) →
            (Cslib.Quantum.Circuit.matrix l : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
                (g.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
              (g.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
                (Cslib.Quantum.Circuit.matrix l : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
          intro l hl
          induction l with
          | nil => simp
          | cons g' tl' ih' =>
            simp only [Cslib.Quantum.Circuit.matrix_cons, Submonoid.coe_mul]
            rw [Matrix.mul_assoc, ← placedGate_matrix_comm g g' (hl g' List.mem_cons_self),
              ← Matrix.mul_assoc, ih' (fun x hx => hl x (List.mem_cons_of_mem _ hx)),
              Matrix.mul_assoc]
        simp only [Cslib.Quantum.Circuit.matrix_cons, Submonoid.coe_mul, htl]
        by_cases hin : isIn g = true
        · simp only [gsIn, gsOut, List.filter_cons, hin, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, Cslib.Quantum.Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_assoc]
        · have hfalse : isIn g = false := Bool.eq_false_iff.mpr hin
          simp only [gsIn, gsOut, List.filter_cons, hfalse, Bool.not_false, Bool.false_eq_true,
            ↓reduceIte, Cslib.Quantum.Circuit.matrix_cons, Submonoid.coe_mul]
          rw [Matrix.mul_assoc,
            hcomm_list (tl.filter isIn) (fun g' hg' => hg_tl g' (List.mem_of_mem_filter hg')),
            ← Matrix.mul_assoc]
    rw [hsplit, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    -- First peel off `gsOut` from `reducedState S` (every gate in `gsOut` is disjoint from `S`).
    have hout_strip : ∀ (l : List (Cslib.Quantum.PlacedGate m)),
        (∀ g ∈ l, ∀ i, g.wires i ∉ S) →
        ∀ Y : Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
          reducedState S ((Cslib.Quantum.Circuit.matrix l : Matrix _ _ ℂ) * Y *
              (Cslib.Quantum.Circuit.matrix l : Matrix _ _ ℂ)ᴴ) = reducedState S Y := by
      intro l hl Y
      induction l generalizing Y with
      | nil => simp
      | cons g tl ih =>
        simp only [Cslib.Quantum.Circuit.matrix_cons, Submonoid.coe_mul, conjTranspose_mul]
        have hre : ((Cslib.Quantum.Circuit.matrix tl : Matrix _ _ ℂ) * (g.matrix : Matrix _ _ ℂ)) *
            Y * ((g.matrix : Matrix _ _ ℂ)ᴴ * (Cslib.Quantum.Circuit.matrix tl : Matrix _ _ ℂ)ᴴ) =
            (Cslib.Quantum.Circuit.matrix tl : Matrix _ _ ℂ) *
              ((g.matrix : Matrix _ _ ℂ) * Y * (g.matrix : Matrix _ _ ℂ)ᴴ) *
              (Cslib.Quantum.Circuit.matrix tl : Matrix _ _ ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
        rw [hre, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)),
          reducedState_conj_placedGate_disjoint S g (hl g List.mem_cons_self) Y]
    have hgsOut_disj : ∀ g ∈ gsOut, ∀ i, g.wires i ∉ S := by
      intro g hg
      have hmem : g ∈ gs := List.mem_of_mem_filter hg
      have hnot : isIn g = false := by simpa [gsOut] using (List.mem_filter.mp hg).2
      rcases hall g hmem with h1 | h2
      · exfalso; simp [isIn, h1] at hnot
      · exact h2
    have hre1 : (Cslib.Quantum.Circuit.matrix gsOut : Matrix _ _ ℂ) *
        ((Cslib.Quantum.Circuit.matrix gsIn : Matrix _ _ ℂ) *
          (X * ((Cslib.Quantum.Circuit.matrix gsIn : Matrix _ _ ℂ)ᴴ *
            (Cslib.Quantum.Circuit.matrix gsOut : Matrix _ _ ℂ)ᴴ))) =
        (Cslib.Quantum.Circuit.matrix gsOut : Matrix _ _ ℂ) *
          ((Cslib.Quantum.Circuit.matrix gsIn : Matrix _ _ ℂ) * X *
            (Cslib.Quantum.Circuit.matrix gsIn : Matrix _ _ ℂ)ᴴ) *
          (Cslib.Quantum.Circuit.matrix gsOut : Matrix _ _ ℂ)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hre1, hout_strip gsOut hgsOut_disj]
    -- Next, `reducedState S Y` is a partial trace of `reducedState (L.stepCone S) Y`.
    have hsub_tr : ∀ Y : Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
        (reducedState S Y).traceNorm ≤ (reducedState (L.stepCone S) Y).traceNorm := by
      intro Y
      let S' := L.stepCone S
      have hSS' : S ⊆ S' := L.subset_stepCone S
      let eSub : ({j : Fin m // j ∈ S'} → Bool) ≃
          ({j : Fin m // j ∈ S} → Bool) × ({j : Fin m // j ∈ S' ∧ j ∉ S} → Bool) :=
        { toFun := fun f => (fun ⟨j, hj⟩ => f ⟨j, hSS' hj⟩, fun ⟨j, hj⟩ => f ⟨j, hj.1⟩)
          invFun := fun ⟨a, b⟩ ⟨j, hj⟩ => if h : j ∈ S then a ⟨j, h⟩ else b ⟨j, hj, h⟩
          left_inv := fun f => by ext ⟨j, hj⟩; dsimp only; split_ifs <;> rfl
          right_inv := fun ⟨a, b⟩ => by
            ext ⟨j, hj⟩
            · simp [hj]
            · simp [hj.2] }
      let eRest : ({j : Fin m // j ∉ S} → Bool) ≃
          ({j : Fin m // j ∈ S' ∧ j ∉ S} → Bool) × ({j : Fin m // j ∉ S'} → Bool) :=
        { toFun := fun f => (fun ⟨j, hj⟩ => f ⟨j, hj.2⟩, fun ⟨j, hj⟩ => f ⟨j, fun h => hj (hSS' h)⟩)
          invFun := fun ⟨b, c⟩ ⟨j, hj⟩ => if h : j ∈ S' then b ⟨j, h, hj⟩ else c ⟨j, h⟩
          left_inv := fun f => by ext ⟨j, hj⟩; dsimp only; split_ifs <;> rfl
          right_inv := fun ⟨b, c⟩ => by
            ext ⟨j, hj⟩
            · simp [hj.1]
            · simp [hj] }
      have hfac : reducedState S Y =
          Cslib.Quantum.partialTraceRight (Matrix.reindex eSub eSub (reducedState S' Y)) := by
        ext a₁ a₂
        simp only [reducedState_apply, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
          submatrix_apply]
        rw [← eRest.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        have hEq : ∀ a, (qubitSplitEquiv S).symm (a, eRest.symm (b, c)) =
            (qubitSplitEquiv S').symm (eSub.symm (a, b), c) := fun a => by
          funext j
          by_cases hjS : j ∈ S
          · have hjS' : j ∈ S' := hSS' hjS
            simp [eSub, hjS, hjS']
          · by_cases hjS' : j ∈ S'
            · simp [eSub, eRest, hjS, hjS']
            · simp [eRest, hjS, hjS']
        rw [hEq a₁, hEq a₂]
      rw [hfac]
      exact (Cslib.Quantum.traceNorm_partialTraceRight_le _).trans_eq (traceNorm_reindex eSub _)
    -- Finally, every gate in `gsIn` lies inside `L.stepCone S`, so preserves `‖reducedState S'
    -- _‖₁`.
    have hin_pres : ∀ (l : List (Cslib.Quantum.PlacedGate m)),
        (∀ g ∈ l, ∀ i, g.wires i ∈ L.stepCone S) →
        ∀ Y : Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
          (reducedState (L.stepCone S) ((Cslib.Quantum.Circuit.matrix l : Matrix _ _ ℂ) * Y *
              (Cslib.Quantum.Circuit.matrix l : Matrix _ _ ℂ)ᴴ)).traceNorm =
            (reducedState (L.stepCone S) Y).traceNorm := by
      intro l hl Y
      induction l generalizing Y with
      | nil => simp
      | cons g tl ih =>
        simp only [Cslib.Quantum.Circuit.matrix_cons, Submonoid.coe_mul, conjTranspose_mul]
        have hre : ((Cslib.Quantum.Circuit.matrix tl : Matrix _ _ ℂ) * (g.matrix : Matrix _ _ ℂ)) *
            Y * ((g.matrix : Matrix _ _ ℂ)ᴴ * (Cslib.Quantum.Circuit.matrix tl : Matrix _ _ ℂ)ᴴ) =
            (Cslib.Quantum.Circuit.matrix tl : Matrix _ _ ℂ) *
              ((g.matrix : Matrix _ _ ℂ) * Y * (g.matrix : Matrix _ _ ℂ)ᴴ) *
              (Cslib.Quantum.Circuit.matrix tl : Matrix _ _ ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
        rw [hre, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
        obtain ⟨U, hU⟩ := exists_unitary_reducedState_conj_placedGate_subset (L.stepCone S) g
          (hl g List.mem_cons_self)
        rw [hU Y]
        exact Matrix.traceNorm_isometry_conj (Matrix.mem_unitaryGroup_iff'.mp U.2) _
    have hgsIn_sub : ∀ g ∈ gsIn, ∀ i, g.wires i ∈ L.stepCone S := by
      intro g hg
      have h := (List.mem_filter.mp hg).2
      simpa [isIn] using h
    exact (hsub_tr _).trans_eq (hin_pres gsIn hgsIn_sub X)
  exact hgen L.gates L.disjoint_wires (fun g hg => L.gate_subset_or_disjoint_stepCone S hg) Δ

/-- **Backward-lightcone trace-norm contraction** for any layered `QNC` circuit:
`‖reducedState O (U_C Δ U_C†)‖₁ ≤ ‖reducedState (C.backLightcone O) Δ‖₁`. -/
theorem traceNorm_reducedState_layeredQNC_le {m : ℕ} :
    ∀ {d : ℕ} (C : LayeredQNC m d) (O : Finset (Fin m))
      (Δ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ),
      (reducedState O ((C.unitary : Matrix _ _ ℂ) * Δ * (C.unitary : Matrix _ _ ℂ)ᴴ)).traceNorm ≤
        (reducedState (C.backLightcone O) Δ).traceNorm
  | 0, C, O, Δ => by
    simp only [LayeredQNC.unitary_zero, OneMemClass.coe_one, one_mul, conjTranspose_one, mul_one]
    exact le_rfl
  | d + 1, C, O, Δ => by
    let C' : LayeredQNC m d := fun l => C l.castSucc
    have hU : (C.unitary : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
        (Cslib.Quantum.Circuit.matrix (C (Fin.last d)).gates :
          Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
        (C'.unitary : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
      rw [LayeredQNC.unitary_eq, LayeredQNC.toCircuit_succ, Cslib.Quantum.Circuit.matrix_append,
        Submonoid.coe_mul, LayeredQNC.unitary_eq]
    rw [hU, conjTranspose_mul]
    have hre : ((Cslib.Quantum.Circuit.matrix (C (Fin.last d)).gates : Matrix _ _ ℂ) *
          (C'.unitary : Matrix _ _ ℂ)) * Δ *
          ((C'.unitary : Matrix _ _ ℂ)ᴴ *
            (Cslib.Quantum.Circuit.matrix (C (Fin.last d)).gates : Matrix _ _ ℂ)ᴴ) =
        (Cslib.Quantum.Circuit.matrix (C (Fin.last d)).gates : Matrix _ _ ℂ) *
          ((C'.unitary : Matrix _ _ ℂ) * Δ * (C'.unitary : Matrix _ _ ℂ)ᴴ) *
          (Cslib.Quantum.Circuit.matrix (C (Fin.last d)).gates : Matrix _ _ ℂ)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hre, LayeredQNC.backLightcone]
    exact (traceNorm_reducedState_layer_le (C (Fin.last d)) O _).trans
      (traceNorm_reducedState_layeredQNC_le C' ((C (Fin.last d)).stepCone O) Δ)

/-- `reducedState S (embedInputAncilla I Δ ρ_anc)` has trace norm bounded by
`‖reducedState_{S ∩ I}(Δ)‖₁` whenever `ρ_anc` is a density matrix. -/
theorem traceNorm_reducedState_embedInputAncilla_le {m : ℕ} (I S : Finset (Fin m))
    (Δ : Matrix ({i : Fin m // i ∈ I} → Bool) ({i : Fin m // i ∈ I} → Bool) ℂ)
    {ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ}
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) :
    (reducedState S (embedInputAncilla I Δ ρ_anc)).traceNorm ≤
      (reducedState (S ∩ I) (embedInputAncilla I Δ (maxMixed ({i : Fin m // i ∉ I} →
        Bool)))).traceNorm := by
  -- Both sides factor as `Δ_{S ∩ I} ⊗ (ρ_anc)_{S \ I}` vs `Δ_{S ∩ I}`!
  let eSI : ({i : Fin m // i ∈ S} → Bool) ≃
      ({i : Fin m // i ∈ S ∩ I} → Bool) × ({i : Fin m // i ∈ S \ I} → Bool) :=
    { toFun := fun f =>
        (fun ⟨i, hi⟩ => f ⟨i, (Finset.mem_inter.mp hi).1⟩,
         fun ⟨i, hi⟩ => f ⟨i, (Finset.mem_sdiff.mp hi).1⟩)
      invFun := fun ⟨a, b⟩ ⟨i, hi⟩ =>
        if h : i ∈ I then a ⟨i, Finset.mem_inter.mpr ⟨hi, h⟩⟩
        else b ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩
      left_inv := fun f => by ext ⟨i, hi⟩; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨a, b⟩ => by
        ext ⟨i, hi⟩
        · simp [(Finset.mem_inter.mp hi).2]
        · simp [(Finset.mem_sdiff.mp hi).2] }
  let eComp : ({i : Fin m // i ∉ S} → Bool) ≃
      ({i : Fin m // i ∈ I ∧ i ∉ S} → Bool) × ({i : Fin m // i ∉ I ∧ i ∉ S} → Bool) :=
    { toFun := fun f => (fun ⟨i, hi⟩ => f ⟨i, hi.2⟩, fun ⟨i, hi⟩ => f ⟨i, hi.2⟩)
      invFun := fun ⟨a, b⟩ ⟨i, hi⟩ =>
        if h : i ∈ I then a ⟨i, h, hi⟩ else b ⟨i, h, hi⟩
      left_inv := fun f => by ext ⟨i, hi⟩; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨a, b⟩ => by
        ext ⟨i, hi⟩
        · simp [hi.1]
        · simp [hi.1] }
  let eIn : ({i : Fin m // i ∈ I} → Bool) ≃
      ({i : Fin m // i ∈ S ∩ I} → Bool) × ({i : Fin m // i ∈ I ∧ i ∉ S} → Bool) :=
    { toFun := fun f =>
        (fun ⟨i, hi⟩ => f ⟨i, (Finset.mem_inter.mp hi).2⟩, fun ⟨i, hi⟩ => f ⟨i, hi.1⟩)
      invFun := fun ⟨a, b⟩ ⟨i, hi⟩ =>
        if h : i ∈ S then a ⟨i, Finset.mem_inter.mpr ⟨h, hi⟩⟩ else b ⟨i, hi, h⟩
      left_inv := fun f => by ext ⟨i, hi⟩; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨a, b⟩ => by
        ext ⟨i, hi⟩
        · simp [(Finset.mem_inter.mp hi).1]
        · simp [hi.2] }
  let eAnc : ({i : Fin m // i ∉ I} → Bool) ≃
      ({i : Fin m // i ∈ S \ I} → Bool) × ({i : Fin m // i ∉ I ∧ i ∉ S} → Bool) :=
    { toFun := fun f =>
        (fun ⟨i, hi⟩ => f ⟨i, (Finset.mem_sdiff.mp hi).2⟩, fun ⟨i, hi⟩ => f ⟨i, hi.1⟩)
      invFun := fun ⟨a, b⟩ ⟨i, hi⟩ =>
        if h : i ∈ S then a ⟨i, Finset.mem_sdiff.mpr ⟨h, hi⟩⟩ else b ⟨i, hi, h⟩
      left_inv := fun f => by ext ⟨i, hi⟩; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨a, b⟩ => by
        ext ⟨i, hi⟩
        · simp [(Finset.mem_sdiff.mp hi).1]
        · simp [hi.2] }
  let Δred := Cslib.Quantum.partialTraceRight (Matrix.reindex eIn eIn Δ)
  let σred := Cslib.Quantum.partialTraceRight (Matrix.reindex eAnc eAnc ρ_anc)
  have hfac : Matrix.reindex eSI eSI (reducedState S (embedInputAncilla I Δ ρ_anc)) =
      Δred ⊗ₖ σred := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.reindex_apply, submatrix_apply, reducedState_apply, embedInputAncilla_apply,
      kroneckerMap_apply, Δred, σred, Cslib.Quantum.partialTraceRight_apply]
    rw [← eComp.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsplit : ∀ (a : {i : Fin m // i ∈ S ∩ I} → Bool) (b : {i : Fin m // i ∈ S \ I} → Bool),
        qubitSplitEquiv I ((qubitSplitEquiv S).symm (eSI.symm (a, b), eComp.symm (u, v))) =
          (eIn.symm (a, u), eAnc.symm (b, v)) := fun a b => by
      ext ⟨i, hi⟩
      · by_cases hS : i ∈ S <;> simp [eSI, eComp, eIn, hi, hS]
      · by_cases hS : i ∈ S <;> simp [eSI, eComp, eAnc, hi, hS]
    simp_rw [hsplit]
  have hσ_dm : Cslib.Quantum.IsDensityMatrix σred :=
    Cslib.Quantum.IsDensityMatrix.partialTraceRight ⟨h_anc.posSemidef.submatrix _,
      by rw [trace_reindex, h_anc.trace_eq_one]⟩
  -- And on `S ∩ I`, `reducedState (S ∩ I) (embedInputAncilla I Δ maxMixed) = Δred`.
  have hrhs : reducedState (S ∩ I)
      (embedInputAncilla I Δ (maxMixed ({i : Fin m // i ∉ I} → Bool))) = Δred := by
    let eComp2 : ({i : Fin m // i ∉ S ∩ I} → Bool) ≃
        ({i : Fin m // i ∈ I ∧ i ∉ S} → Bool) × ({i : Fin m // i ∉ I} → Bool) :=
      { toFun := fun f =>
          (fun ⟨i, hi⟩ => f ⟨i, fun h => hi.2 (Finset.mem_inter.mp h).1⟩,
           fun ⟨i, hi⟩ => f ⟨i, fun h => hi (Finset.mem_inter.mp h).2⟩)
        invFun := fun ⟨u, w⟩ ⟨i, hi⟩ =>
          if h : i ∈ I then u ⟨i, h, fun hS => hi (Finset.mem_inter.mpr ⟨hS, h⟩)⟩
          else w ⟨i, h⟩
        left_inv := fun f => by ext ⟨i, hi⟩; dsimp only; split_ifs <;> rfl
        right_inv := fun ⟨u, w⟩ => by
          ext ⟨i, hi⟩
          · simp [hi.1]
          · simp [hi] }
    ext a₁ a₂
    simp only [reducedState_apply, embedInputAncilla_apply, Matrix.reindex_apply, submatrix_apply,
      Δred, Cslib.Quantum.partialTraceRight_apply]
    rw [← eComp2.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsplit : ∀ (a : {i : Fin m // i ∈ S ∩ I} → Bool) (w : {i : Fin m // i ∉ I} → Bool),
        qubitSplitEquiv I ((qubitSplitEquiv (S ∩ I)).symm (a, eComp2.symm (u, w))) =
          (eIn.symm (a, u), w) := fun a w => by
      ext ⟨i, hi⟩
      · by_cases hS : i ∈ S <;> simp [eComp2, eIn, hi, hS]
      · simp [eComp2, hi]
    simp_rw [hsplit]
    rw [← Finset.mul_sum]
    have htr : ∑ w : {i : Fin m // i ∉ I} → Bool, maxMixed ({i : Fin m // i ∉ I} → Bool) w w = 1 :=
      (isDensityMatrix_maxMixed _).trace_eq_one
    rw [htr, mul_one]
  rw [← traceNorm_reindex eSI, hfac, traceNorm_kronecker,
    traceNorm_eq_one_of_isDensityMatrix hσ_dm, mul_one, hrhs]

/-- Forward-lightcone factorization (`eq:ac0` in `main.tex` L648):
running any depth-`d` layered `QNC` circuit `C` on maximally mixed input register `I` and
arbitrary ancilla state `ρ_anc` on `Iᶜ` produces a state that is maximally mixed outside
`R = C.fwdLightcone Iᶜ` and tensored with some density matrix `σ_R` on `R`. -/
theorem qncFullOutputState_maxMixed_eq_embed {m : ℕ} :
    ∀ {d : ℕ} (C : LayeredQNC m d) (I : Finset (Fin m))
      {ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ},
      Cslib.Quantum.IsDensityMatrix ρ_anc →
      ∃ (σ_R : Matrix ({i : Fin m // i ∈ C.fwdLightcone Iᶜ} → Bool)
          ({i : Fin m // i ∈ C.fwdLightcone Iᶜ} → Bool) ℂ),
        Cslib.Quantum.IsDensityMatrix σ_R ∧
        (C.unitary : Matrix _ _ ℂ) *
          embedInputAncilla I (maxMixed ({i : Fin m // i ∈ I} → Bool)) ρ_anc *
          (C.unitary : Matrix _ _ ℂ)ᴴ =
        embedInputAncilla (C.fwdLightcone Iᶜ)ᶜ
          (maxMixed ({i : Fin m // i ∈ (C.fwdLightcone Iᶜ)ᶜ} → Bool))
          (Matrix.reindex
            (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool))
            (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool)) σ_R)
              := by
  intro d
  induction d with
  | zero =>
    intro C I ρ_anc h_anc
    dsimp only [LayeredQNC.fwdLightcone]
    let eR : ({i : Fin m // i ∈ Iᶜ} → Bool) ≃ ({i : Fin m // i ∉ I} → Bool) :=
      Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => Finset.mem_compl) (Equiv.refl Bool)
    refine ⟨Matrix.reindex eR.symm eR.symm ρ_anc,
      ⟨h_anc.posSemidef.submatrix _, by
        have htr := trace_reindex eR.symm ρ_anc
        rw [h_anc.trace_eq_one] at htr
        exact htr⟩, ?_⟩
    simp only [LayeredQNC.unitary_zero, OneMemClass.coe_one, Matrix.one_mul, conjTranspose_one,
      Matrix.mul_one]
    ext x y
    simp only [embedInputAncilla_apply, Matrix.reindex_apply, maxMixed_apply]
    congr 1
    · have hcard : Fintype.card ({i : Fin m // i ∈ I} → Bool) =
          Fintype.card ({i : Fin m // i ∈ Iᶜᶜ} → Bool) := by
        simp [compl_compl]
      have heq : ((qubitSplitEquiv I x).1 = (qubitSplitEquiv I y).1) ↔
          ((qubitSplitEquiv Iᶜᶜ x).1 = (qubitSplitEquiv Iᶜᶜ y).1) := by
        constructor
        · intro h; funext ⟨i, hi⟩
          simpa only [qubitSplitEquiv_apply_fst] using congrFun h ⟨i, by simpa using hi⟩
        · intro h; funext ⟨i, hi⟩
          simpa only [qubitSplitEquiv_apply_fst] using congrFun h ⟨i, by simpa using hi⟩
      rw [hcard, if_congr heq rfl rfl]
      exact (maxMixed_apply _ _).symm
    · simp only [Equiv.symm_symm]
      congr 1
      · funext ⟨i, hi⟩
        change (qubitSplitEquiv I x).2 ⟨i, hi⟩ = (qubitSplitEquiv Iᶜᶜ x).2 ⟨i, by simpa using hi⟩
        simp only [qubitSplitEquiv_apply_snd]
      · funext ⟨i, hi⟩
        change (qubitSplitEquiv I y).2 ⟨i, hi⟩ = (qubitSplitEquiv Iᶜᶜ y).2 ⟨i, by simpa using hi⟩
        simp only [qubitSplitEquiv_apply_snd]
  | succ d ih =>
    intro C I ρ_anc h_anc
    let C' : LayeredQNC m d := fun l => C l.castSucc
    let L := C (Fin.last d)
    obtain ⟨σ, hσ_dm, hprev⟩ := ih C' I h_anc
    let R := C'.fwdLightcone Iᶜ
    let R' := L.stepCone R
    have hRR' : R ⊆ R' := L.subset_stepCone R
    -- Re-express `embedInputAncilla Rᶜ maxMixed σ̃` as `embedInputAncilla R'ᶜ maxMixed σ_ext` on
    -- `R'`.
    let eR' : ({i : Fin m // i ∈ R'} → Bool) ≃
        ({i : Fin m // i ∈ R' \ R} → Bool) × ({i : Fin m // i ∈ R} → Bool) :=
      { toFun := fun f =>
          (fun ⟨i, hi⟩ => f ⟨i, (Finset.mem_sdiff.mp hi).1⟩, fun ⟨i, hi⟩ => f ⟨i, hRR' hi⟩)
        invFun := fun ⟨a, b⟩ ⟨i, hi⟩ =>
          if h : i ∈ R then b ⟨i, h⟩ else a ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩
        left_inv := fun f => by ext ⟨i, hi⟩; dsimp only; split_ifs <;> rfl
        right_inv := fun ⟨a, b⟩ => by
          ext ⟨i, hi⟩
          · simp [(Finset.mem_sdiff.mp hi).2]
          · simp [hi] }
    let σ_ext : Matrix ({i : Fin m // i ∈ R'} → Bool) ({i : Fin m // i ∈ R'} → Bool) ℂ :=
      Matrix.reindex eR'.symm eR'.symm
        (maxMixed ({i : Fin m // i ∈ R' \ R} → Bool) ⊗ₖ σ)
    have hσ_ext_dm : Cslib.Quantum.IsDensityMatrix σ_ext := by
      have hkron := isDensityMatrix_kronecker
        (isDensityMatrix_maxMixed ({i : Fin m // i ∈ R' \ R} → Bool)) hσ_dm
      exact ⟨hkron.posSemidef.submatrix _, by rw [trace_reindex, hkron.trace_eq_one]⟩
    -- Prove that conjugating `embedInputAncilla R'ᶜ maxMixed σ_ext` by any gate wholly in `R'`
    -- only conjugates `σ_ext` by a unitary, and any gate wholly in `R'ᶜ` leaves it fixed!
    have hgate_step : ∀ (g : Cslib.Quantum.PlacedGate m)
        (hg : (∀ i, g.wires i ∈ R') ∨ (∀ i, g.wires i ∉ R'))
        (τ : Matrix ({i : Fin m // i ∈ R'} → Bool) ({i : Fin m // i ∈ R'} → Bool) ℂ),
        Cslib.Quantum.IsDensityMatrix τ →
        ∃ τ' : Matrix ({i : Fin m // i ∈ R'} → Bool) ({i : Fin m // i ∈ R'} → Bool) ℂ,
          Cslib.Quantum.IsDensityMatrix τ' ∧
          (g.matrix : Matrix _ _ ℂ) *
            embedInputAncilla R'ᶜ (maxMixed ({i : Fin m // i ∈ R'ᶜ} → Bool))
              (Matrix.reindex
                (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool))
                (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool)) τ) *
            (g.matrix : Matrix _ _ ℂ)ᴴ =
          embedInputAncilla R'ᶜ (maxMixed ({i : Fin m // i ∈ R'ᶜ} → Bool))
            (Matrix.reindex
              (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool))
              (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool)) τ')
                := by
      intro g hg τ hτ
      -- Helper: on `R'ᶜ × R'`, `g.matrix` is either `1 ⊗ U_R'` or `U_{R'ᶜ} ⊗ 1`.
      let eSplit := qubitSplitEquiv R'ᶜ
      let eSub : ({i : Fin m // i ∉ R'ᶜ} → Bool) ≃ ({i : Fin m // i ∈ R'} → Bool) :=
        Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool)
      have heSub : ∀ (b : ({i : Fin m // i ∈ R'} → Bool)) (j : Fin m) (hj : j ∈ R')
          (hjc : j ∉ R'ᶜ), eSub.symm b ⟨j, hjc⟩ = b ⟨j, hj⟩ := fun _ _ _ _ => rfl
      let ePair : (Fin m → Bool) ≃ ({i : Fin m // i ∈ R'ᶜ} → Bool) × ({i : Fin m // i ∈ R'} →
        Bool) :=
        eSplit.trans (Equiv.prodCongr (Equiv.refl _) eSub)
      have hePair : ∀ a b, ePair.symm (a, b) = eSplit.symm (a, eSub.symm b) := fun _ _ => rfl
      have hre_mul : ∀ A B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
          Matrix.reindex ePair ePair (A * B) =
            Matrix.reindex ePair ePair A * Matrix.reindex ePair ePair B := fun A B => by
        ext p q
        simp only [Matrix.reindex_apply, submatrix_apply, Matrix.mul_apply]
        exact (ePair.symm.sum_comp fun k => A (ePair.symm p) k * B k (ePair.symm q)).symm
      have hre_conj : ∀ A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
          Matrix.reindex ePair ePair Aᴴ = (Matrix.reindex ePair ePair A)ᴴ := fun A => by
        ext p q; rfl
      have hemb_all : ∀ M : Matrix ({i : Fin m // i ∈ R'} → Bool) ({i : Fin m // i ∈ R'} → Bool) ℂ,
          Matrix.reindex ePair ePair
            (embedInputAncilla R'ᶜ (maxMixed ({i : Fin m // i ∈ R'ᶜ} → Bool))
              (Matrix.reindex
                (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool))
                (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp)
                  (Equiv.refl Bool)) M)) =
            maxMixed ({i : Fin m // i ∈ R'ᶜ} → Bool) ⊗ₖ M := fun M => by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [Matrix.reindex_apply, submatrix_apply, embedInputAncilla_apply,
          kroneckerMap_apply, hePair, eSplit, Equiv.apply_symm_apply]
        congr 1
      rcases hg with hin | hout
      · -- Gate wholly inside `R'`, i.e., disjoint from `R'ᶜ`: acts as `1_{R'ᶜ} ⊗ U_R'`.
        let UR' : Matrix ({i : Fin m // i ∈ R'} → Bool) ({i : Fin m // i ∈ R'} → Bool) ℂ :=
          Matrix.of fun b₁ b₂ =>
            if ∀ j : {j : Fin m // j ∈ R'}, (¬ ∃ i, g.wires i = j.1) → b₁ j = b₂ j then
              (g.gate : Matrix _ _ ℂ) (fun i => b₁ ⟨g.wires i, hin i⟩) (fun i => b₂ ⟨g.wires i,
                hin i⟩)
            else 0
        have hgm : Matrix.reindex ePair ePair (g.matrix : Matrix _ _ ℂ) = 1 ⊗ₖ UR' := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          simp only [Matrix.reindex_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply,
            ite_mul, one_mul, zero_mul, hePair]
          rw [Cslib.Quantum.PlacedGate.matrix_apply]
          have hcond : (∀ j : Fin m, (¬ ∃ i, g.wires i = j) →
              eSplit.symm (a₁, eSub.symm b₁) j = eSplit.symm (a₂, eSub.symm b₂) j) ↔
            a₁ = a₂ ∧ (∀ j : {j : Fin m // j ∈ R'}, (¬ ∃ i, g.wires i = j.1) → b₁ j = b₂ j) := by
            constructor
            · intro h
              refine ⟨funext fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ hnot => ?_⟩
              · have hnot : ¬ ∃ i, g.wires i = j := fun ⟨i, hi⟩ =>
                  (Finset.mem_compl.mp hj) (hi.symm ▸ hin i)
                simpa [eSplit, hj] using h j hnot
              · have hjc : j ∉ R'ᶜ := by simp [hj]
                have hjj := h j hnot
                simpa only [eSplit, qubitSplitEquiv_symm_apply_of_notMem _ _ _ hjc,
                  heSub _ j hj hjc] using hjj
            · rintro ⟨ha, hb⟩ j hnot
              by_cases hj : j ∈ R'ᶜ
              · simp [eSplit, hj, ha]
              · have hj' : j ∈ R' := by simpa using hj
                simp only [eSplit, qubitSplitEquiv_symm_apply_of_notMem _ _ _ hj,
                  heSub _ j hj' hj]
                exact hb ⟨j, hj'⟩ hnot
          have h1 : eSplit.symm (a₁, eSub.symm b₁) ∘ g.wires = fun i => b₁ ⟨g.wires i, hin i⟩ :=
            funext fun i => by
              have hc : g.wires i ∉ R'ᶜ := by simp [hin i]
              simp only [Function.comp_apply, eSplit, qubitSplitEquiv_symm_apply_of_notMem _ _ _ hc,
                heSub _ _ (hin i) hc]
          have h2 : eSplit.symm (a₂, eSub.symm b₂) ∘ g.wires = fun i => b₂ ⟨g.wires i, hin i⟩ :=
            funext fun i => by
              have hc : g.wires i ∉ R'ᶜ := by simp [hin i]
              simp only [Function.comp_apply, eSplit, qubitSplitEquiv_symm_apply_of_notMem _ _ _ hc,
                heSub _ _ (hin i) hc]
          rw [if_congr hcond (by rw [h1, h2]) rfl]
          simp only [UR', Matrix.of_apply]
          split_ifs <;> simp_all
        have hUR'_unit : UR' ∈ Matrix.unitaryGroup ({i : Fin m // i ∈ R'} → Bool) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff']
          have hgU := Matrix.mem_unitaryGroup_iff'.mp g.matrix.2
          have h1 := congrArg (Matrix.reindex ePair ePair) hgU
          rw [star_eq_conjTranspose, hre_mul, hre_conj, hgm, conjTranspose_kronecker,
            conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul] at h1
          ext b₁ b₂
          have h0 := congrArg (fun M => M (fun _ => false, b₁) (fun _ => false, b₂)) h1
          simpa [star_eq_conjTranspose, kroneckerMap_apply, Matrix.one_apply,
            ePair.symm.injective.eq_iff] using h0
        refine ⟨UR' * τ * UR'ᴴ, hτ.conj_unitary hUR'_unit, ?_⟩
        apply (Matrix.reindex ePair ePair).injective
        rw [hre_mul, hre_mul, hre_conj, hgm, hemb_all τ, hemb_all (UR' * τ * UR'ᴴ),
          conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one]
      · -- Gate wholly outside `R'` (in `R'ᶜ`): acts as `U_{R'ᶜ} ⊗ 1` and fixes `maxMixed`.
        have hinC : ∀ i, g.wires i ∈ R'ᶜ := fun i => Finset.mem_compl.mpr (hout i)
        let UC : Matrix ({i : Fin m // i ∈ R'ᶜ} → Bool) ({i : Fin m // i ∈ R'ᶜ} → Bool) ℂ :=
          Matrix.of fun a₁ a₂ =>
            if ∀ j : {j : Fin m // j ∈ R'ᶜ}, (¬ ∃ i, g.wires i = j.1) → a₁ j = a₂ j then
              (g.gate : Matrix _ _ ℂ) (fun i => a₁ ⟨g.wires i, hinC i⟩) (fun i => a₂ ⟨g.wires i,
                hinC i⟩)
            else 0
        have hgm : Matrix.reindex ePair ePair (g.matrix : Matrix _ _ ℂ) = UC ⊗ₖ 1 := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          simp only [Matrix.reindex_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply,
            mul_ite, mul_one, mul_zero, hePair]
          rw [Cslib.Quantum.PlacedGate.matrix_apply]
          have hcond : (∀ j : Fin m, (¬ ∃ i, g.wires i = j) →
              eSplit.symm (a₁, eSub.symm b₁) j = eSplit.symm (a₂, eSub.symm b₂) j) ↔
            b₁ = b₂ ∧ (∀ j : {j : Fin m // j ∈ R'ᶜ}, (¬ ∃ i, g.wires i = j.1) → a₁ j = a₂ j) := by
            constructor
            · intro h
              refine ⟨funext fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ hnot => ?_⟩
              · have hnot : ¬ ∃ i, g.wires i = j := fun ⟨i, hi⟩ => hout i (hi.symm ▸ hj)
                have hjc : j ∉ R'ᶜ := by simp [hj]
                have hjj := h j hnot
                simpa only [eSplit, qubitSplitEquiv_symm_apply_of_notMem _ _ _ hjc,
                  heSub _ j hj hjc] using hjj
              · simpa [eSplit, hj] using h j hnot
            · rintro ⟨hb, ha⟩ j hnot
              by_cases hj : j ∈ R'ᶜ
              · simpa [eSplit, hj] using ha ⟨j, hj⟩ hnot
              · have hj' : j ∈ R' := by simpa using hj
                simp only [eSplit, qubitSplitEquiv_symm_apply_of_notMem _ _ _ hj,
                  heSub _ j hj' hj, hb]
          have h1 : eSplit.symm (a₁, eSub.symm b₁) ∘ g.wires = fun i => a₁ ⟨g.wires i, hinC i⟩ :=
            funext fun i => by simp [eSplit, hinC i]
          have h2 : eSplit.symm (a₂, eSub.symm b₂) ∘ g.wires = fun i => a₂ ⟨g.wires i, hinC i⟩ :=
            funext fun i => by simp [eSplit, hinC i]
          rw [if_congr hcond (by rw [h1, h2]) rfl]
          simp only [UC, Matrix.of_apply]
          split_ifs <;> simp_all
        have hUC_unit : UC * UCᴴ = 1 := by
          have hgU := Matrix.mem_unitaryGroup_iff.mp g.matrix.2
          have h1 := congrArg (Matrix.reindex ePair ePair) hgU
          rw [star_eq_conjTranspose, hre_mul, hre_conj, hgm, conjTranspose_kronecker,
            conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one] at h1
          ext a₁ a₂
          have h0 := congrArg (fun M => M (a₁, fun _ => false) (a₂, fun _ => false)) h1
          simpa [kroneckerMap_apply, Matrix.one_apply, ePair.symm.injective.eq_iff] using h0
        refine ⟨τ, hτ, ?_⟩
        apply (Matrix.reindex ePair ePair).injective
        rw [hre_mul, hre_mul, hre_conj, hgm, hemb_all τ, conjTranspose_kronecker, conjTranspose_one,
          ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        have hfix : UC * maxMixed ({i : Fin m // i ∈ R'ᶜ} → Bool) * UCᴴ =
            maxMixed ({i : Fin m // i ∈ R'ᶜ} → Bool) := by
          have hm : maxMixed ({i : Fin m // i ∈ R'ᶜ} → Bool) =
              ((Fintype.card ({i : Fin m // i ∈ R'ᶜ} → Bool) : ℂ)⁻¹) • (1 : Matrix _ _ ℂ) := by
            ext a b; simp [maxMixed_apply, Matrix.smul_apply, Matrix.one_apply]
          rw [hm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUC_unit]
        rw [hfix]
    -- First rewrite the previous state as `embedInputAncilla R'ᶜ maxMixed σ_ext`.
    have hprev' : (C'.unitary : Matrix _ _ ℂ) *
          embedInputAncilla I (maxMixed ({i : Fin m // i ∈ I} → Bool)) ρ_anc *
          (C'.unitary : Matrix _ _ ℂ)ᴴ =
        embedInputAncilla R'ᶜ (maxMixed ({i : Fin m // i ∈ R'ᶜ} → Bool))
          (Matrix.reindex
            (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool))
            (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool))
            σ_ext) := by
      rw [hprev]
      ext x y
      simp only [embedInputAncilla_apply, Matrix.reindex_apply, submatrix_apply, kroneckerMap_apply,
        Equiv.symm_symm, σ_ext, maxMixed_apply]
      have hcard_mul : (Fintype.card ({i : Fin m // i ∈ Rᶜ} → Bool) : ℂ) =
          (Fintype.card ({i : Fin m // i ∈ R'ᶜ} → Bool) : ℂ) *
            (Fintype.card ({i : Fin m // i ∈ R' \ R} → Bool) : ℂ) := by
        norm_cast
        rw [← Fintype.card_prod]
        refine Fintype.card_congr
          { toFun := fun f =>
              (fun ⟨i, hi⟩ => f ⟨i, Finset.mem_compl.mpr fun hR =>
                  (Finset.mem_compl.mp hi) (hRR' hR)⟩,
               fun ⟨i, hi⟩ => f ⟨i, Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2⟩)
            invFun := fun ⟨a, b⟩ ⟨i, hi⟩ =>
              if h : i ∈ R' then b ⟨i, Finset.mem_sdiff.mpr ⟨h, Finset.mem_compl.mp hi⟩⟩
              else a ⟨i, Finset.mem_compl.mpr h⟩
            left_inv := fun f => by ext ⟨i, hi⟩; dsimp only; split_ifs <;> rfl
            right_inv := fun ⟨a, b⟩ => by
              ext ⟨i, hi⟩
              · simp [Finset.mem_compl.mp hi]
              · simp [(Finset.mem_sdiff.mp hi).1] }
      let eFromR : ({i : Fin m // i ∈ R} → Bool) ≃ ({i : Fin m // i ∉ Rᶜ} → Bool) :=
        Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool)
      let eFromR' : ({i : Fin m // i ∈ R'} → Bool) ≃ ({i : Fin m // i ∉ R'ᶜ} → Bool) :=
        Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool)
      have heq_iff : ((qubitSplitEquiv Rᶜ x).1 = (qubitSplitEquiv Rᶜ y).1) ↔
          ((qubitSplitEquiv R'ᶜ x).1 = (qubitSplitEquiv R'ᶜ y).1 ∧
            (eR' (eFromR'.symm (qubitSplitEquiv R'ᶜ x).2)).1 =
            (eR' (eFromR'.symm (qubitSplitEquiv R'ᶜ y).2)).1) := by
        constructor
        · intro h
          refine ⟨funext fun ⟨i, hi⟩ => ?_, funext fun ⟨i, hi⟩ => ?_⟩
          · simpa only [qubitSplitEquiv_apply_fst] using
              congrFun h ⟨i, Finset.mem_compl.mpr fun hR => (Finset.mem_compl.mp hi) (hRR' hR)⟩
          · change (qubitSplitEquiv R'ᶜ x).2 ⟨i, by simp [(Finset.mem_sdiff.mp hi).1]⟩ =
              (qubitSplitEquiv R'ᶜ y).2 ⟨i, by simp [(Finset.mem_sdiff.mp hi).1]⟩
            simpa only [qubitSplitEquiv_apply_snd, qubitSplitEquiv_apply_fst] using
              congrFun h ⟨i, Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2⟩
        · rintro ⟨h1, h2⟩
          funext ⟨i, hi⟩
          by_cases hR' : i ∈ R'
          · have h2i := congrFun h2 ⟨i, Finset.mem_sdiff.mpr ⟨hR', Finset.mem_compl.mp hi⟩⟩
            change (qubitSplitEquiv R'ᶜ x).2 ⟨i, by simp [hR']⟩ =
              (qubitSplitEquiv R'ᶜ y).2 ⟨i, by simp [hR']⟩ at h2i
            simpa only [qubitSplitEquiv_apply_snd, qubitSplitEquiv_apply_fst] using h2i
          · simpa only [qubitSplitEquiv_apply_fst] using
              congrFun h1 ⟨i, Finset.mem_compl.mpr hR'⟩
      have hσ_arg : ∀ z, (eR' (eFromR'.symm (qubitSplitEquiv R'ᶜ z).2)).2 =
          eFromR.symm (qubitSplitEquiv Rᶜ z).2 := fun z => funext fun ⟨i, hi⟩ => by
        change (qubitSplitEquiv R'ᶜ z).2 ⟨i, by simp [hRR' hi]⟩ =
          (qubitSplitEquiv Rᶜ z).2 ⟨i, by simp [hi]⟩
        simp only [qubitSplitEquiv_apply_snd]
      change (if ((qubitSplitEquiv Rᶜ x).1 = (qubitSplitEquiv Rᶜ y).1) then
          (Fintype.card ({i : Fin m // i ∈ Rᶜ} → Bool) : ℂ)⁻¹ else 0) *
          σ (eFromR.symm (qubitSplitEquiv Rᶜ x).2) (eFromR.symm (qubitSplitEquiv Rᶜ y).2) =
        (if ((qubitSplitEquiv R'ᶜ x).1 = (qubitSplitEquiv R'ᶜ y).1) then
          (Fintype.card ({i : Fin m // i ∈ R'ᶜ} → Bool) : ℂ)⁻¹ else 0) *
          ((if (eR' (eFromR'.symm (qubitSplitEquiv R'ᶜ x).2)).1 =
              (eR' (eFromR'.symm (qubitSplitEquiv R'ᶜ y).2)).1 then
            (Fintype.card ({i : Fin m // i ∈ R' \ R} → Bool) : ℂ)⁻¹ else 0) *
            σ (eR' (eFromR'.symm (qubitSplitEquiv R'ᶜ x).2)).2
              (eR' (eFromR'.symm (qubitSplitEquiv R'ᶜ y).2)).2)
      rw [hσ_arg x, hσ_arg y, hcard_mul, mul_inv]
      by_cases h : (qubitSplitEquiv Rᶜ x).1 = (qubitSplitEquiv Rᶜ y).1
      · obtain ⟨h1, h2⟩ := heq_iff.mp h
        simp only [h, h1, h2, ↓reduceIte, mul_assoc]
      · have hnot := mt heq_iff.mpr h
        by_cases h1 : (qubitSplitEquiv R'ᶜ x).1 = (qubitSplitEquiv R'ᶜ y).1
        · have h2 : (eR' (eFromR'.symm (qubitSplitEquiv R'ᶜ x).2)).1 ≠
            (eR' (eFromR'.symm (qubitSplitEquiv R'ᶜ y).2)).1 := fun h2 => hnot ⟨h1, h2⟩
          simp [h, h1, h2]
        · simp [h, h1]
    -- Apply layer `L` gate by gate using `hgate_step`!
    have hlayer : ∀ (gs : List (Cslib.Quantum.PlacedGate m)),
        (∀ g ∈ gs, (∀ i, g.wires i ∈ R') ∨ (∀ i, g.wires i ∉ R')) →
        ∀ (τ : Matrix ({i : Fin m // i ∈ R'} → Bool) ({i : Fin m // i ∈ R'} → Bool) ℂ),
          Cslib.Quantum.IsDensityMatrix τ →
          ∃ τ' : Matrix ({i : Fin m // i ∈ R'} → Bool) ({i : Fin m // i ∈ R'} → Bool) ℂ,
            Cslib.Quantum.IsDensityMatrix τ' ∧
            (Cslib.Quantum.Circuit.matrix gs : Matrix _ _ ℂ) *
              embedInputAncilla R'ᶜ (maxMixed ({i : Fin m // i ∈ R'ᶜ} → Bool))
                (Matrix.reindex
                  (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool))
                  (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool))
                  τ) *
              (Cslib.Quantum.Circuit.matrix gs : Matrix _ _ ℂ)ᴴ =
            embedInputAncilla R'ᶜ (maxMixed ({i : Fin m // i ∈ R'ᶜ} → Bool))
              (Matrix.reindex
                (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool))
                (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ => by simp) (Equiv.refl Bool))
                τ') := by
      intro gs hgs
      induction gs with
      | nil => intro τ hτ; exact ⟨τ, hτ, by simp⟩
      | cons g tl ihtl =>
        intro τ hτ
        obtain ⟨τ₁, hτ₁, h1⟩ := hgate_step g (hgs g List.mem_cons_self) τ hτ
        obtain ⟨τ₂, hτ₂, h2⟩ := ihtl (fun x hx => hgs x (List.mem_cons_of_mem _ hx)) τ₁ hτ₁
        refine ⟨τ₂, hτ₂, ?_⟩
        simp only [Cslib.Quantum.Circuit.matrix_cons, Submonoid.coe_mul, conjTranspose_mul]
        have hre : ∀ X : Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
            ((Cslib.Quantum.Circuit.matrix tl : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
              (g.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)) *
            X * ((g.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ *
              (Cslib.Quantum.Circuit.matrix tl : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ) =
            (Cslib.Quantum.Circuit.matrix tl : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
              ((g.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) * X *
                (g.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ) *
              (Cslib.Quantum.Circuit.matrix tl : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ :=
          fun _ => by simp only [Matrix.mul_assoc]
        rw [hre, h1, h2]
    have hL_split : ∀ g ∈ L.gates, (∀ i, g.wires i ∈ R') ∨ (∀ i, g.wires i ∉ R') := by
      intro g hg
      rcases L.gate_subset_or_disjoint_stepCone R hg with hin | hout
      · exact Or.inl hin
      · right
        intro i hi
        rcases (L.mem_stepCone_iff R (g.wires i)).mp hi with hR | ⟨g', hg', ⟨i', hi'⟩, ⟨j', hj'⟩⟩
        · exact hout i hR
        · -- `g` and `g'` share wire `g.wires i = g'.wires j'`, so `g = g'`, contradicting `hout`.
          have hg_eq : g = g' := by
            by_contra hne
            rcases List.pairwise_iff_getElem.mp L.disjoint_wires with hpw
            obtain ⟨k₁, hk₁, heq₁⟩ := List.mem_iff_getElem.mp hg
            obtain ⟨k₂, hk₂, heq₂⟩ := List.mem_iff_getElem.mp hg'
            rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
            · have hdisj := hpw k₁ k₂ hk₁ hk₂ hlt
              rw [heq₁, heq₂] at hdisj; exact hdisj i j' hj'.symm
            · exact hne (heq₁.symm.trans heq₂)
            · have hdisj := hpw k₂ k₁ hk₂ hk₁ hgt
              rw [heq₁, heq₂] at hdisj; exact hdisj j' i hj'
          have ⟨j₀, hj₀⟩ : ∃ j : Fin g.arity, g.wires j ∈ R := hg_eq ▸ ⟨i', hi'⟩
          exact hout j₀ hj₀
    obtain ⟨σ', hσ'_dm, hfin⟩ := hlayer L.gates hL_split σ_ext hσ_ext_dm
    refine ⟨σ', hσ'_dm, ?_⟩
    have hU : (C.unitary : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
        (Cslib.Quantum.Circuit.matrix L.gates : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
          (C'.unitary : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
      rw [LayeredQNC.unitary_eq, LayeredQNC.toCircuit_succ, Cslib.Quantum.Circuit.matrix_append,
        Submonoid.coe_mul, LayeredQNC.unitary_eq]
    rw [hU, conjTranspose_mul]
    have hre : ∀ X : Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
        ((Cslib.Quantum.Circuit.matrix L.gates : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
          (C'.unitary : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)) * X *
          ((C'.unitary : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ *
            (Cslib.Quantum.Circuit.matrix L.gates : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ) =
        (Cslib.Quantum.Circuit.matrix L.gates : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
          ((C'.unitary : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) * X *
            (C'.unitary : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ) *
          (Cslib.Quantum.Circuit.matrix L.gates : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)ᴴ :=
      fun _ => by simp only [Matrix.mul_assoc]
    rw [hre, hprev', hfin]
    rfl

/-- Min-entropy lower bound for `qncFullOutputDist` on maximally mixed inputs (`main.tex` L657):
every outcome string `x : Fin m →
  Bool` has probability at most `2^{|R|} / 2^m ≤ 2^{2^d · |Iᶜ|} / 2^m`. -/
theorem qncFullOutputDist_maxMixed_apply_le {m d : ℕ} (C : LayeredQNC m d) (I : Finset (Fin m))
    {ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ}
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) (x : Fin m → Bool) :
    (qncFullOutputDist C I (maxMixed ({i : Fin m // i ∈ I} → Bool)) ρ_anc
        (isDensityMatrix_maxMixed _) h_anc x).toReal ≤
      (2 : ℝ) ^ (C.fwdLightcone Iᶜ).card / (2 : ℝ) ^ m := by
  obtain ⟨σ_R, hσ_dm, hfac⟩ := qncFullOutputState_maxMixed_eq_embed C I h_anc
  rw [qncFullOutputDist_eq, Cslib.Quantum.POVM.measureDensity_apply,
    ENNReal.toReal_ofReal (Cslib.Quantum.POVM.basis.densityProb_nonneg
      ((isDensityMatrix_embedInputAncilla I (isDensityMatrix_maxMixed _) h_anc).conj_unitary
        C.unitary.2).posSemidef x),
    Cslib.Quantum.POVM.densityProb_basis, hfac]
  simp only [embedInputAncilla_apply, Matrix.reindex_apply, submatrix_apply, maxMixed_apply,
    ↓reduceIte]
  set r := (C.fwdLightcone Iᶜ).card
  have hcard : (Fintype.card ({i : Fin m // i ∈ (C.fwdLightcone Iᶜ)ᶜ} → Bool) : ℝ) =
      (2 : ℝ) ^ (m - r) := by
    simp [Fintype.card_coe, r]
  have hdiag_le : ∀ a, (σ_R a a).re ≤ 1 := fun a => by
    have hnonneg : ∀ b, 0 ≤ (σ_R b b).re := fun b => by
      simpa [Cslib.Quantum.POVM.densityProb_basis] using
        Cslib.Quantum.POVM.basis.densityProb_nonneg hσ_dm.posSemidef b
    have htr : ∑ b, (σ_R b b).re = 1 := by
      have h := congrArg Complex.re hσ_dm.trace_eq_one
      simpa [Matrix.trace, diag_apply, Complex.re_sum] using h
    rw [← htr]
    exact Finset.single_le_sum (fun b _ => hnonneg b) (Finset.mem_univ a)
  have hle_m : r ≤ m := by simpa [r] using Finset.card_le_univ (C.fwdLightcone Iᶜ)
  have hre : ∀ z : ℂ,
      (((Fintype.card ({i : Fin m // i ∈ (C.fwdLightcone Iᶜ)ᶜ} → Bool) : ℂ)⁻¹) * z).re =
        ((2 : ℝ) ^ (m - r))⁻¹ * z.re := fun z => by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, hcard, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  calc
    ((2 : ℝ) ^ (m - r))⁻¹ * (σ_R _ _).re ≤ ((2 : ℝ) ^ (m - r))⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (hdiag_le _) (by positivity)
    _ = (2 : ℝ) ^ r / (2 : ℝ) ^ m := by
      have hpow : (2 : ℝ) ^ r * (2 : ℝ) ^ (m - r) = (2 : ℝ) ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hle_m]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - r) := by positivity
      have hposm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      field_simp [hpos.ne', hposm.ne']
      linarith

/-- When there are no ancillae (`I = univ`), `qncFullOutputDist` on the maximally mixed input state
is exactly the uniform distribution on `Fin m → Bool`. -/
theorem qncFullOutputDist_maxMixed_noAncilla {m d : ℕ} (C : LayeredQNC m d)
    {ρ_anc : Matrix ({i : Fin m // i ∉ (Finset.univ : Finset (Fin m))} → Bool)
      ({i : Fin m // i ∉ (Finset.univ : Finset (Fin m))} → Bool) ℂ}
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) :
    qncFullOutputDist C Finset.univ (maxMixed _) ρ_anc (isDensityMatrix_maxMixed _) h_anc =
      Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool) := by
  ext x
  have hle := qncFullOutputDist_maxMixed_apply_le C Finset.univ h_anc x
  have hfwd : C.fwdLightcone (Finset.univ : Finset (Fin m))ᶜ = ∅ := by
    have h0 := C.card_fwdLightcone_le (Finset.univ : Finset (Fin m))ᶜ
    simp only [Finset.compl_univ, Finset.card_empty, mul_zero, Nat.le_zero,
      Finset.card_eq_zero] at h0
    rw [Finset.compl_univ]
    exact h0
  rw [hfwd, Finset.card_empty, pow_zero] at hle
  -- Every probability is `≤ 1 / 2^m`, and they sum to `1`, hence every probability equals `1 /
  -- 2^m`.
  let p := qncFullOutputDist C Finset.univ (maxMixed _) ρ_anc (isDensityMatrix_maxMixed _) h_anc
  have hle_all : ∀ y : Fin m → Bool, (p y).toReal ≤ 1 / (2 : ℝ) ^ m := fun y => by
    have hy := qncFullOutputDist_maxMixed_apply_le C Finset.univ h_anc y
    rw [hfwd, Finset.card_empty, pow_zero] at hy
    exact hy
  have hsum : ∑ y : Fin m → Bool, (p y).toReal = 1 := by
    have h := p.tsum_coe; rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun y _ => PMF.apply_ne_top p y), ENNReal.toReal_one] at h'
  have hsum_unif : ∑ _y : Fin m → Bool, (1 / (2 : ℝ) ^ m) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, one_div]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have heq_toReal : (p x).toReal = 1 / (2 : ℝ) ^ m := by
    by_contra hne
    have hlt : (p x).toReal < 1 / (2 : ℝ) ^ m := lt_of_le_of_ne (hle_all x) hne
    have hsum_lt : ∑ y : Fin m → Bool, (p y).toReal < ∑ _y : Fin m → Bool, (1 / (2 : ℝ) ^ m) :=
      Finset.sum_lt_sum (fun y _ => hle_all y) ⟨x, Finset.mem_univ x, hlt⟩
    linarith
  have hne_top : p x ≠ ⊤ := PMF.apply_ne_top p x
  rw [← ENNReal.ofReal_toReal hne_top, heq_toReal,
    Cslib.Probability.PMF.uniformOfFintype_apply]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    one_div, ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]


end Papers.arxiv_2507_18796
