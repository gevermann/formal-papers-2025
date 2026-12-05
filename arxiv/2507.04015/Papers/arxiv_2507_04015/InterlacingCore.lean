module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.InterlacingOrth

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3-Cycle Branch-Split/Merge Interlacing Step Unitary (`exists_moveUnitary`)

Embeds the exact Case 1 and Case 2 real-orthogonal matrices from `InterlacingOrth.lean` into
`LocalWire M` via a 3-cycle unitary wrapped by equal-eigenvalue 2×2 branch split/merge rotations.
-/

namespace Papers.arxiv_2507_04015

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix Polynomial

/-! ### Part 4: `CoreWire`, `LocalWire`, 3-Cycle Embedding & `moveUnitary` -/

public section

/-- Active core wire: `M` grid coordinates (`Sum.inl r`) plus two dummies (`0` and `M_big`). -/
abbrev CoreWire (M : ℕ) := Fin M ⊕ Fin 2

/-- Local 1-step wire: untouched branch `Fin M`, active `CoreWire M`, and 1-step sink
`CoreWire M`. -/
abbrev LocalWire (M : ℕ) := Fin M ⊕ CoreWire M ⊕ CoreWire M

/-- Required upper eigenvalue `M_big` for a single interlacing move `mv` at base shift `s ≥ 0`
and step tolerance `δ > 0`. -/
@[expose] noncomputable def moveMReq {M : ℕ} (T : Fin M → ℝ) (mv : InterlacingMove M)
    (s δ : ℝ) : ℝ :=
  match mv with
  | .case1 _ _ _ _ => max 1 (∑ r : Fin M, (T r + s + δ))
  | .case2 n aIdx bIdx _ =>
      let a := optVal T ∘ aIdx
      let b := T ∘ bIdx
      let c := (∑ i : Fin (n + 1), a i) - ∑ j : Fin n, b j
      let B := ∑ i : Fin (n + 1), (crossA a b i / prodA a i) * (a i) ^ 2
      max (max 1 (∑ r : Fin M, (T r + s + δ))) (s + δ + |c| + B / δ)

/-- Post-step (`t + 1`) diagonal eigenvalues on `LocalWire M`. -/
@[expose] def localDiagPrev {M : ℕ} (T : Fin M → ℝ) (s M_big : ℝ) : LocalWire M → ℝ
  | .inl r => T r + s
  | .inr (.inl (.inl r)) => T r + s
  | .inr (.inl (.inr 0)) => s
  | .inr (.inl (.inr 1)) => M_big
  | .inr (.inr _) => 0

lemma localDiagPrev_inl {M : ℕ} (T : Fin M → ℝ) (s M_big : ℝ) (r : Fin M) :
    localDiagPrev T s M_big (.inl r) = T r + s := rfl

lemma localDiagPrev_core_inl {M : ℕ} (T : Fin M → ℝ) (s M_big : ℝ) (r : Fin M) :
    localDiagPrev T s M_big (.inr (.inl (.inl r))) = T r + s := rfl

lemma localDiagPrev_core_zero {M : ℕ} (T : Fin M → ℝ) (s M_big : ℝ) :
    localDiagPrev T s M_big (.inr (.inl (.inr 0))) = s := rfl

lemma localDiagPrev_core_one {M : ℕ} (T : Fin M → ℝ) (s M_big : ℝ) :
    localDiagPrev T s M_big (.inr (.inl (.inr 1))) = M_big := rfl

lemma localDiagPrev_sink {M : ℕ} (T : Fin M → ℝ) (s M_big : ℝ) (c : CoreWire M) :
    localDiagPrev T s M_big (.inr (.inr c)) = 0 := rfl

/-- Pre-step (`t`) diagonal eigenvalues on `LocalWire M`. -/
@[expose] def localDiagNext {M : ℕ} (T : Fin M → ℝ) (s δ M_big : ℝ) : LocalWire M → ℝ
  | .inl r => T r + s + δ
  | .inr (.inl (.inl r)) => T r + s + δ
  | .inr (.inl (.inr 0)) => s + δ
  | .inr (.inl (.inr 1)) => M_big
  | .inr (.inr _) => M_big

lemma localDiagNext_inl {M : ℕ} (T : Fin M → ℝ) (s δ M_big : ℝ) (r : Fin M) :
    localDiagNext T s δ M_big (.inl r) = T r + s + δ := rfl

lemma localDiagNext_core_inl {M : ℕ} (T : Fin M → ℝ) (s δ M_big : ℝ) (r : Fin M) :
    localDiagNext T s δ M_big (.inr (.inl (.inl r))) = T r + s + δ := rfl

lemma localDiagNext_core_zero {M : ℕ} (T : Fin M → ℝ) (s δ M_big : ℝ) :
    localDiagNext T s δ M_big (.inr (.inl (.inr 0))) = s + δ := rfl

lemma localDiagNext_core_one {M : ℕ} (T : Fin M → ℝ) (s δ M_big : ℝ) :
    localDiagNext T s δ M_big (.inr (.inl (.inr 1))) = M_big := rfl

lemma localDiagNext_sink {M : ℕ} (T : Fin M → ℝ) (s δ M_big : ℝ) (c : CoreWire M) :
    localDiagNext T s δ M_big (.inr (.inr c)) = M_big := rfl

/-- Pure amplitude vector supported on the untouched branch `.inl r` with entries `√(μ r)`. -/
@[expose] noncomputable def branchAmp {M : ℕ} (μ : Fin M → ℝ) : LocalWire M → ℂ
  | .inl r => (Real.sqrt (μ r) : ℂ)
  | .inr _ => 0

lemma branchAmp_inl {M : ℕ} (μ : Fin M → ℝ) (r : Fin M) :
    branchAmp μ (.inl r) = (Real.sqrt (μ r) : ℂ) := rfl

lemma branchAmp_inr {M : ℕ} (μ : Fin M → ℝ) (x : CoreWire M ⊕ CoreWire M) :
    branchAmp μ (.inr x) = 0 := rfl

end

/-- Map an optional grid index into `CoreWire M` (`none ↦ dummy_0`, `some r ↦ inl r`). -/
@[expose] public def optToCore {M : ℕ} : Option (Fin M) → CoreWire M
  | none => .inr 0
  | some r => .inl r

public lemma optToCore_none {M : ℕ} : optToCore (M := M) none = .inr 0 := rfl

public lemma optToCore_some {M : ℕ} (r : Fin M) : optToCore (some r) = .inl r := rfl

/-- Block-diagonal 2×2 real rotation acting on each `{.inl r, .inr (.inl (.inl r))}` pair. -/
@[expose] public noncomputable def branchRot {M : ℕ} (c s : Fin M → ℝ) :
    Matrix (LocalWire M) (LocalWire M) ℂ :=
  Matrix.of fun w₁ w₂ =>
    match w₁, w₂ with
    | .inl r₁, .inl r₂ => if r₁ = r₂ then (c r₁ : ℂ) else 0
    | .inl r₁, .inr (.inl (.inl r₂)) => if r₁ = r₂ then (-s r₁ : ℂ) else 0
    | .inr (.inl (.inl r₁)), .inl r₂ => if r₁ = r₂ then (s r₁ : ℂ) else 0
    | .inr (.inl (.inl r₁)), .inr (.inl (.inl r₂)) => if r₁ = r₂ then (c r₁ : ℂ) else 0
    | _, _ => if w₁ = w₂ then 1 else 0

public lemma branchRot_apply {M : ℕ} (c s : Fin M → ℝ) (w₁ w₂ : LocalWire M) :
    branchRot c s w₁ w₂ =
      match w₁, w₂ with
      | .inl r₁, .inl r₂ => if r₁ = r₂ then (c r₁ : ℂ) else 0
      | .inl r₁, .inr (.inl (.inl r₂)) => if r₁ = r₂ then (-s r₁ : ℂ) else 0
      | .inr (.inl (.inl r₁)), .inl r₂ => if r₁ = r₂ then (s r₁ : ℂ) else 0
      | .inr (.inl (.inl r₁)), .inr (.inl (.inl r₂)) => if r₁ = r₂ then (c r₁ : ℂ) else 0
      | _, _ => if w₁ = w₂ then 1 else 0 := rfl

public lemma branchRot_mem_unitaryGroup {M : ℕ} {c s : Fin M → ℝ}
    (hcs : ∀ r, c r ^ 2 + s r ^ 2 = 1) :
    branchRot c s ∈ unitaryGroup (LocalWire M) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext w₁ w₂
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
  have hsum : ∀ f : LocalWire M → ℂ, ∑ w : LocalWire M, f w =
      (∑ r : Fin M, f (.inl r)) +
      ((∑ r : Fin M, f (.inr (.inl (.inl r)))) + ∑ d : Fin 2, f (.inr (.inl (.inr d)))) +
      ∑ cw : CoreWire M, f (.inr (.inr cw)) := fun f => by
    simp only [Fintype.sum_sum_type, add_assoc]
  rw [hsum]
  rcases w₁ with r₁ | (r₁ | d₁) | cw₁ <;> rcases w₂ with r₂ | (r₂ | d₂) | cw₂ <;>
    simp only [branchRot, Matrix.of_apply, reduceCtorEq, ite_false, star_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, Complex.star_def,
      Sum.inl.injEq, Sum.inr.injEq]
  · rw [Finset.sum_eq_single r₁, Finset.sum_eq_single r₁]
    · by_cases h : r₁ = r₂
      · subst h; simp only [ite_true, Complex.conj_ofReal]
        have h1 : (c r₁ : ℂ) * (c r₁ : ℂ) + (s r₁ : ℂ) * (s r₁ : ℂ) =
            ((c r₁ ^ 2 + s r₁ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [h1, hcs r₁]; simp
      · simp [h]
    · intro r _ hr; simp [hr]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro r _ hr; simp [hr]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single r₁, Finset.sum_eq_single r₁]
    · by_cases h : r₁ = r₂
      · subst h; simp only [ite_true, Complex.conj_ofReal]; ring
      · simp [h]
    · intro r _ hr; simp [hr]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro r _ hr; simp [hr]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single r₁, Finset.sum_eq_single r₁]
    · by_cases h : r₁ = r₂
      · subst h; simp only [ite_true, map_neg, Complex.conj_ofReal]; ring
      · simp [h]
    · intro r _ hr; simp [hr]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro r _ hr; simp [hr]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single r₁, Finset.sum_eq_single r₁]
    · by_cases h : r₁ = r₂
      · subst h; simp only [ite_true, map_neg, Complex.conj_ofReal]
        have h1 : (-(s r₁ : ℂ)) * (-(s r₁ : ℂ)) + (c r₁ : ℂ) * (c r₁ : ℂ) =
            ((c r₁ ^ 2 + s r₁ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [h1, hcs r₁]; simp
      · simp [h]
    · intro r _ hr; simp [hr]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro r _ hr; simp [hr]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single d₁]
    · by_cases h : d₁ = d₂ <;> simp [h]
    · intro d _ hd; simp [hd]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single cw₁]
    · by_cases h : cw₁ = cw₂ <;> simp [h]
    · intro cw _ hcw; simp [hcw]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

public lemma branchRot_comm_diag {M : ℕ} (c s : Fin M → ℝ) (D : LocalWire M → ℝ)
    (hD : ∀ r : Fin M, D (.inl r) = D (.inr (.inl (.inl r)))) :
    branchRot c s * Matrix.diagonal (fun w => (D w : ℂ)) =
      Matrix.diagonal (fun w => (D w : ℂ)) * branchRot c s := by
  ext w₁ w₂
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases w₁ with r₁ | (r₁ | d₁) | cw₁ <;> rcases w₂ with r₂ | (r₂ | d₂) | cw₂ <;>
    simp only [branchRot, Matrix.of_apply] <;>
    split_ifs with h <;>
    simp_all [mul_comm]

public lemma branchRot_conj_diag {M : ℕ} {c s : Fin M → ℝ}
    (hcs : ∀ r, c r ^ 2 + s r ^ 2 = 1) (D : LocalWire M → ℝ)
    (hD : ∀ r : Fin M, D (.inl r) = D (.inr (.inl (.inl r)))) :
    (branchRot c s)ᴴ * Matrix.diagonal (fun w => (D w : ℂ)) * branchRot c s =
      Matrix.diagonal (fun w => (D w : ℂ)) := by
  have hU : (branchRot c s)ᴴ * branchRot c s = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (branchRot_mem_unitaryGroup hcs)
  rw [Matrix.mul_assoc, ← branchRot_comm_diag c s D hD, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Universal 3-cycle unitary on `LocalWire M` for a size-`K` real orthogonal matrix `U`: maps
`dst i ──Uᵀ──▶ src i`, `src i ──I──▶ sink i`, `sink i ──I──▶ dst i`, and fixes the complement. -/
@[expose] public noncomputable def threeCycleUnitary {M K : ℕ}
    (src dst : Fin K → CoreWire M) (U : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (LocalWire M) (LocalWire M) ℂ :=
  let srcW : Fin K → LocalWire M := fun i => .inr (.inl (src i))
  let dstW : Fin K → LocalWire M := fun i => .inr (.inl (dst i))
  let snkW : Fin K → LocalWire M := fun i => .inr (.inr (src i))
  Matrix.of fun w₁ w₂ =>
    if h1 : ∃ i, srcW i = w₁ then
      if h2 : ∃ j, dstW j = w₂ then (U (Classical.choose h2) (Classical.choose h1) : ℂ) else 0
    else if h1 : ∃ i, snkW i = w₁ then
      if h2 : ∃ j, srcW j = w₂ then
        if Classical.choose h1 = Classical.choose h2 then 1 else 0
      else 0
    else if h1 : ∃ i, dstW i = w₁ then
      if h2 : ∃ j, snkW j = w₂ then
        if Classical.choose h1 = Classical.choose h2 then 1 else 0
      else 0
    else
      if w₁ = w₂ then 1 else 0

public lemma threeCycleUnitary_props {M K : ℕ}
    {src dst : Fin K → CoreWire M}
    (hsrc_inj : Function.Injective src) (hdst_inj : Function.Injective dst)
    (hdisj : ∀ i j, src i ≠ dst j)
    {U : Matrix (Fin K) (Fin K) ℝ} (hUUT : U * Uᵀ = 1)
    {Dprev Dnext : LocalWire M → ℝ}
    (hD_comp : ∀ w, Dprev w ≤ Dnext w)
    (hD_src_nn : ∀ i, 0 ≤ Dnext (.inr (.inl (src i))))
    (hD_snk_prev : ∀ i, Dprev (.inr (.inr (src i))) = 0)
    (hD_snk_next : ∀ i, Dprev (.inr (.inl (dst i))) ≤ Dnext (.inr (.inr (src i))))
    (hD_orth : (Matrix.diagonal (fun j => (Dnext (.inr (.inl (dst j))) : ℂ)) -
      (U.map Complex.ofReal) * Matrix.diagonal (fun i => (Dprev (.inr (.inl (src i))) : ℂ)) *
        (U.map Complex.ofReal)ᴴ).PosSemidef) :
    let V := threeCycleUnitary src dst U
    V ∈ unitaryGroup (LocalWire M) ℂ ∧
    (Matrix.diagonal (fun w => (Dnext w : ℂ)) -
      Vᴴ * Matrix.diagonal (fun w => (Dprev w : ℂ)) * V).PosSemidef ∧
    (∀ (x : Fin K → ℝ) (y : Fin M → ℝ),
      let vin : LocalWire M → ℂ := fun w =>
        match w with
        | .inl r => (y r : ℂ)
        | .inr (.inl c) => ∑ j : Fin K, if dst j = c then (x j : ℂ) else 0
        | .inr (.inr _) => 0
      V *ᵥ vin = fun w =>
        match w with
        | .inl r => (y r : ℂ)
        | .inr (.inl c) => ∑ i : Fin K, if src i = c then (∑ j : Fin K, U j i * x j : ℝ) else 0
        | .inr (.inr _) => 0) := by
  intro V
  let srcW : Fin K → LocalWire M := fun i => .inr (.inl (src i))
  let dstW : Fin K → LocalWire M := fun i => .inr (.inl (dst i))
  let snkW : Fin K → LocalWire M := fun i => .inr (.inr (src i))
  have hsrcW_inj : Function.Injective srcW := fun a b h =>
    hsrc_inj (Sum.inl.inj (Sum.inr.inj h))
  have hdstW_inj : Function.Injective dstW := fun a b h =>
    hdst_inj (Sum.inl.inj (Sum.inr.inj h))
  have hsnkW_inj : Function.Injective snkW := fun a b h =>
    hsrc_inj (Sum.inr.inj (Sum.inr.inj h))
  have hsd : ∀ i j, srcW i ≠ dstW j := fun i j h => hdisj i j (Sum.inl.inj (Sum.inr.inj h))
  have hsk : ∀ i j, srcW i ≠ snkW j := fun i j h => by cases h
  have hdk : ∀ i j, dstW i ≠ snkW j := fun i j h => by cases h
  -- Action of `V` on any vector `v : LocalWire M → ℂ`
  have hV_mulVec : ∀ (v : LocalWire M → ℂ) (w : LocalWire M),
      (V *ᵥ v) w =
        if h : ∃ i, srcW i = w then ∑ j : Fin K, (U j (Classical.choose h) : ℂ) * v (dstW j)
        else if h : ∃ i, snkW i = w then v (srcW (Classical.choose h))
        else if h : ∃ i, dstW i = w then v (snkW (Classical.choose h))
        else v w := by
    intro v w
    simp only [mulVec, dotProduct, V, threeCycleUnitary, Matrix.of_apply]
    change (∑ x : LocalWire M,
        (if h1 : ∃ i, srcW i = w then
          if h2 : ∃ j, dstW j = x then (U (Classical.choose h2) (Classical.choose h1) : ℂ) else 0
        else if h1 : ∃ i, snkW i = w then
          if h2 : ∃ j, srcW j = x then
            if Classical.choose h1 = Classical.choose h2 then 1 else 0
          else 0
        else if h1 : ∃ i, dstW i = w then
          if h2 : ∃ j, snkW j = x then
            if Classical.choose h1 = Classical.choose h2 then 1 else 0
          else 0
        else if w = x then 1 else 0) * v x) = _
    by_cases h1 : ∃ i, srcW i = w
    · simp only [h1, ↓reduceDIte]
      have hsum : (∑ w₂ : LocalWire M, (if h2 : ∃ j, dstW j = w₂ then
            (U (Classical.choose h2) (Classical.choose h1) : ℂ) else 0) * v w₂) =
          ∑ w₂ ∈ Finset.univ.image dstW, (if h2 : ∃ j, dstW j = w₂ then
            (U (Classical.choose h2) (Classical.choose h1) : ℂ) else 0) * v w₂ := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun w₂ _ hw₂ => ?_)
        have hnot : ¬∃ j, dstW j = w₂ := by
          rintro ⟨j, rfl⟩; exact hw₂ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        simp [hnot]
      rw [hsum, Finset.sum_image (fun a _ b _ h => hdstW_inj h)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hex : ∃ j', dstW j' = dstW j := ⟨j, rfl⟩
      have hch : Classical.choose hex = j := hdstW_inj (Classical.choose_spec hex)
      simp only [hex, ↓reduceDIte, hch]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : ∃ i, snkW i = w
      · simp only [h2, ↓reduceDIte]
        rw [Finset.sum_eq_single (srcW (Classical.choose h2))]
        · have hex : ∃ j, srcW j = srcW (Classical.choose h2) := ⟨Classical.choose h2, rfl⟩
          have hch : Classical.choose hex = Classical.choose h2 :=
            hsrcW_inj (Classical.choose_spec hex)
          simp [hex, hch]
        · intro w₂ _ hw₂
          by_cases hex : ∃ j, srcW j = w₂
          · have hne : Classical.choose h2 ≠ Classical.choose hex := fun heq =>
              hw₂ ((Classical.choose_spec hex).symm.trans (congr_arg srcW heq.symm))
            simp [hex, hne]
          · simp [hex]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : ∃ i, dstW i = w
        · simp only [h3, ↓reduceDIte]
          rw [Finset.sum_eq_single (snkW (Classical.choose h3))]
          · have hex : ∃ j, snkW j = snkW (Classical.choose h3) := ⟨Classical.choose h3, rfl⟩
            have hch : Classical.choose hex = Classical.choose h3 :=
              hsnkW_inj (Classical.choose_spec hex)
            simp [hex, hch]
          · intro w₂ _ hw₂
            by_cases hex : ∃ j, snkW j = w₂
            · have hne : Classical.choose h3 ≠ Classical.choose hex := fun heq =>
                hw₂ ((Classical.choose_spec hex).symm.trans (congr_arg snkW heq.symm))
              simp [hex, hne]
            · simp [hex]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · simp only [h3, ↓reduceDIte]
          rw [Finset.sum_eq_single w]
          · simp
          · intro w₂ _ hw₂; simp [Ne.symm hw₂]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
  -- Helper: split `∑ w : LocalWire M, f w` into `srcW`, `dstW`, `snkW`, and complement
  have hpart : ∀ f : LocalWire M → ℂ, ∑ w : LocalWire M, f w =
      (∑ i : Fin K, f (srcW i)) + (∑ j : Fin K, f (dstW j)) +
      (∑ i : Fin K, f (snkW i)) +
      ∑ w ∈ Finset.univ.filter (fun w => (¬∃ i, srcW i = w) ∧
        (¬∃ j, dstW j = w) ∧ (¬∃ i, snkW i = w)), f w := by
    intro f
    let S1 := Finset.univ.image srcW
    let S2 := Finset.univ.image dstW
    let S3 := Finset.univ.image snkW
    let S4 := Finset.univ.filter (fun w => (¬∃ i, srcW i = w) ∧
      (¬∃ j, dstW j = w) ∧ (¬∃ i, snkW i = w))
    have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr (fun w hw1 hw2 => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw2
      exact hsd i j hj.symm)
    have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr (fun w hw1 hw3 => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw3
      exact hsk i j hj.symm)
    have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr (fun w hw2 hw3 => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw2
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw3
      exact hdk i j hj.symm)
    have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := Finset.disjoint_left.mpr (fun w hw hw4 => by
      have h4 := (Finset.mem_filter.mp hw4).2
      rcases Finset.mem_union.mp hw with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; exact h4.1 ⟨i, rfl⟩
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2; exact h4.2.1 ⟨j, rfl⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h3; exact h4.2.2 ⟨i, rfl⟩)
    have huniv : Finset.univ = (S1 ∪ S2 ∪ S3) ∪ S4 := by
      ext w; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        true_and, true_iff, S1, S2, S3, S4]
      by_cases h1 : ∃ i, srcW i = w
      · exact Or.inl (Or.inl (Or.inl h1))
      · by_cases h2 : ∃ j, dstW j = w
        · exact Or.inl (Or.inl (Or.inr h2))
        · by_cases h3 : ∃ i, snkW i = w
          · exact Or.inl (Or.inr h3)
          · exact Or.inr ⟨h1, h2, h3⟩
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hd123_4, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.sum_union hd12, Finset.sum_image (fun a _ b _ h => hsrcW_inj h),
      Finset.sum_image (fun a _ b _ h => hdstW_inj h),
      Finset.sum_image (fun a _ b _ h => hsnkW_inj h)]
  -- Helper: evaluate `V *ᵥ v` cleanly on `srcW`, `dstW`, `snkW`, and complement
  have hVv_src : ∀ (v : LocalWire M → ℂ) (i : Fin K),
      (V *ᵥ v) (srcW i) = ∑ j : Fin K, (U j i : ℂ) * v (dstW j) := fun v i => by
    rw [hV_mulVec]
    have hex : ∃ i', srcW i' = srcW i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := hsrcW_inj (Classical.choose_spec hex)
    simp only [hex, ↓reduceDIte, hch]
  have hVv_snk : ∀ (v : LocalWire M → ℂ) (i : Fin K),
      (V *ᵥ v) (snkW i) = v (srcW i) := fun v i => by
    rw [hV_mulVec]
    have hn1 : ¬∃ j, srcW j = snkW i := fun ⟨j, hj⟩ => hsk j i hj
    have hex : ∃ i', snkW i' = snkW i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := hsnkW_inj (Classical.choose_spec hex)
    simp only [hn1, hex, ↓reduceDIte, hch]
  have hVv_dst : ∀ (v : LocalWire M → ℂ) (j : Fin K),
      (V *ᵥ v) (dstW j) = v (snkW j) := fun v j => by
    rw [hV_mulVec]
    have hn1 : ¬∃ i, srcW i = dstW j := fun ⟨i, hi⟩ => hsd i j hi
    have hn2 : ¬∃ i, snkW i = dstW j := fun ⟨i, hi⟩ => hdk j i hi.symm
    have hex : ∃ j', dstW j' = dstW j := ⟨j, rfl⟩
    have hch : Classical.choose hex = j := hdstW_inj (Classical.choose_spec hex)
    simp only [hn1, hn2, hex, ↓reduceDIte, hch]
  have hVv_comp : ∀ (v : LocalWire M → ℂ) (w : LocalWire M),
      (¬∃ i, srcW i = w) → (¬∃ j, dstW j = w) → (¬∃ i, snkW i = w) →
      (V *ᵥ v) w = v w := fun v w h1 h2 h3 => by
    rw [hV_mulVec]; simp only [h1, h2, h3, ↓reduceDIte]
  -- 1. Unitarity via norm preservation (or direct `Vᴴ * V = 1` via polarization)
  have hV_unit : V ∈ unitaryGroup (LocalWire M) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM]
    intro ψ
    have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) V) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      have hcast : ((∑ w : LocalWire M, ‖(V *ᵥ ψ.ofLp) w‖ ^ 2 : ℝ) : ℂ) =
          ((∑ w : LocalWire M, ‖ψ.ofLp w‖ ^ 2 : ℝ) : ℂ) := by
        have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [Complex.ofReal_sum, Complex.ofReal_sum]
        simp_rw [hnorm]
        rw [hpart (fun w => star ((V *ᵥ ψ.ofLp) w) * (V *ᵥ ψ.ofLp) w),
            hpart (fun w => star (ψ.ofLp w) * ψ.ofLp w)]
        simp_rw [hVv_src, hVv_dst, hVv_snk]
        have hcomp_eq : (∑ w ∈ Finset.univ.filter (fun w => (¬∃ i, srcW i = w) ∧
              (¬∃ j, dstW j = w) ∧ (¬∃ i, snkW i = w)),
              star ((V *ᵥ ψ.ofLp) w) * (V *ᵥ ψ.ofLp) w) =
            ∑ w ∈ Finset.univ.filter (fun w => (¬∃ i, srcW i = w) ∧
              (¬∃ j, dstW j = w) ∧ (¬∃ i, snkW i = w)),
              star (ψ.ofLp w) * ψ.ofLp w :=
          Finset.sum_congr rfl (fun w hw => by
            have h := (Finset.mem_filter.mp hw).2
            rw [hVv_comp _ w h.1 h.2.1 h.2.2])
        rw [hcomp_eq]
        have hU_sum : (∑ i : Fin K, star (∑ j : Fin K, (U j i : ℂ) * ψ.ofLp (dstW j)) *
              (∑ j : Fin K, (U j i : ℂ) * ψ.ofLp (dstW j))) =
            ∑ j : Fin K, star (ψ.ofLp (dstW j)) * ψ.ofLp (dstW j) := by
          simp_rw [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j₁ _ => ?_)
          rw [Finset.sum_comm]
          have hinner : ∀ j₂ : Fin K, (∑ i : Fin K,
              (starRingEnd ℂ) (ψ.ofLp (dstW j₁)) * (U j₁ i : ℂ) *
                ((U j₂ i : ℂ) * ψ.ofLp (dstW j₂))) =
              (starRingEnd ℂ) (ψ.ofLp (dstW j₁)) *
                (((∑ i : Fin K, U j₁ i * U j₂ i : ℝ) : ℂ) * ψ.ofLp (dstW j₂)) := fun j₂ => by
            push_cast; rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => by ring)
          simp_rw [hinner]
          rw [Finset.sum_eq_single j₁]
          · have h11 : ∑ i : Fin K, U j₁ i * U j₁ i = 1 := by
              have := congr_fun (congr_fun hUUT j₁) j₁
              simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using this
            rw [h11]; simp
          · intro j₂ _ hj2
            have h12 : ∑ i : Fin K, U j₁ i * U j₂ i = 0 := by
              have := congr_fun (congr_fun hUUT j₁) j₂
              simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply, Ne.symm hj2] using this
            rw [h12]; simp
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hU_sum]; ring
      exact Complex.ofReal_injective hcast
    have hnn1 : 0 ≤ ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) V) ψ‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖ψ‖ := norm_nonneg _
    nlinarith
  -- 2. PSD inequality `diagonal Dnext - Vᴴ * diagonal Dprev * V ≥ 0`
  have hV_psd : (Matrix.diagonal (fun w => (Dnext w : ℂ)) -
      Vᴴ * Matrix.diagonal (fun w => (Dprev w : ℂ)) * V).PosSemidef := by
    have hH : (Matrix.diagonal (fun w => (Dnext w : ℂ)) -
        Vᴴ * Matrix.diagonal (fun w => (Dprev w : ℂ)) * V).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose]
      have hdn : (Matrix.diagonal (fun w => (Dnext w : ℂ)))ᴴ =
          Matrix.diagonal (fun w => (Dnext w : ℂ)) := by
        ext a b; simp only [conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : a = b <;> simp [h, Ne.symm]
      have hdp : (Matrix.diagonal (fun w => (Dprev w : ℂ)))ᴴ =
          Matrix.diagonal (fun w => (Dprev w : ℂ)) := by
        ext a b; simp only [conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : a = b <;> simp [h, Ne.symm]
      rw [hdn, hdp, Matrix.mul_assoc]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH (fun v => ?_)
    have hquad : star v ⬝ᵥ ((Matrix.diagonal (fun w => (Dnext w : ℂ)) -
          Vᴴ * Matrix.diagonal (fun w => (Dprev w : ℂ)) * V) *ᵥ v) =
        (∑ w : LocalWire M, (Dnext w : ℂ) * (star (v w) * v w)) -
        (∑ w : LocalWire M, (Dprev w : ℂ) * (star ((V *ᵥ v) w) * (V *ᵥ v) w)) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
      congr 1
      · simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
        exact Finset.sum_congr rfl (fun w _ => by ring)
      · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
          ← Matrix.star_mulVec]
        simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
        exact Finset.sum_congr rfl (fun w _ => by ring)
    have hD_snk_prev' : ∀ i : Fin K, Dprev (snkW i) = 0 := hD_snk_prev
    rw [hquad, hpart (fun w => (Dnext w : ℂ) * (star (v w) * v w)),
        hpart (fun w => (Dprev w : ℂ) * (star ((V *ᵥ v) w) * (V *ᵥ v) w))]
    simp_rw [hVv_src, hVv_dst, hVv_snk, hD_snk_prev', Complex.ofReal_zero]
    let vdst : Fin K → ℂ := fun j => v (dstW j)
    have hterm_dst : (∑ j : Fin K, (Dnext (dstW j) : ℂ) * (star (v (dstW j)) * v (dstW j))) -
        (∑ i : Fin K, (Dprev (srcW i) : ℂ) *
          (star (∑ j : Fin K, (U j i : ℂ) * v (dstW j)) *
            (∑ j : Fin K, (U j i : ℂ) * v (dstW j)))) =
        star vdst ⬝ᵥ ((Matrix.diagonal (fun j => (Dnext (.inr (.inl (dst j))) : ℂ)) -
          (U.map Complex.ofReal) * Matrix.diagonal (fun i => (Dprev (.inr (.inl (src i))) : ℂ)) *
            (U.map Complex.ofReal)ᴴ) *ᵥ vdst) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
      congr 1
      · simp only [dotProduct, mulVec_diagonal, Pi.star_apply, vdst, dstW]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
          ← Matrix.conjTranspose_conjTranspose (U.map Complex.ofReal),
          ← Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        simp only [Pi.star_apply, mulVec, dotProduct, conjTranspose_apply,
          Matrix.map_apply, Complex.star_def, vdst, srcW, map_sum, map_mul, Complex.conj_ofReal]
        refine Finset.sum_congr rfl (fun i _ => by ring)
    have h1_nn : (0 : ℂ) ≤ ∑ i : Fin K, (Dnext (srcW i) : ℂ) * (star (v (srcW i)) * v (srcW i)) :=
      Finset.sum_nonneg (fun i _ => by
        rw [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        have : (0 : ℝ) ≤ Dnext (srcW i) * ‖v (srcW i)‖ ^ 2 :=
          mul_nonneg (hD_src_nn i) (sq_nonneg _)
        exact_mod_cast this)
    have h2_nn : (0 : ℂ) ≤ ∑ i : Fin K, ((Dnext (snkW i) - Dprev (dstW i) : ℝ) : ℂ) *
        (star (v (snkW i)) * v (snkW i)) :=
      Finset.sum_nonneg (fun i _ => by
        rw [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        have : (0 : ℝ) ≤ (Dnext (snkW i) - Dprev (dstW i)) * ‖v (snkW i)‖ ^ 2 :=
          mul_nonneg (sub_nonneg.mpr (hD_snk_next i)) (sq_nonneg _)
        exact_mod_cast this)
    have h3_nn : (0 : ℂ) ≤ ∑ w ∈ Finset.univ.filter (fun w => (¬∃ i, srcW i = w) ∧
          (¬∃ j, dstW j = w) ∧ (¬∃ i, snkW i = w)),
        ((Dnext w - Dprev w : ℝ) : ℂ) * (star (v w) * v w) :=
      Finset.sum_nonneg (fun w _ => by
        rw [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        have : (0 : ℝ) ≤ (Dnext w - Dprev w) * ‖v w‖ ^ 2 :=
          mul_nonneg (sub_nonneg.mpr (hD_comp w)) (sq_nonneg _)
        exact_mod_cast this)
    have h4_nn : (0 : ℂ) ≤ star vdst ⬝ᵥ
        ((Matrix.diagonal (fun j => (Dnext (.inr (.inl (dst j))) : ℂ)) -
        (U.map Complex.ofReal) * Matrix.diagonal (fun i => (Dprev (.inr (.inl (src i))) : ℂ)) *
          (U.map Complex.ofReal)ᴴ) *ᵥ vdst) := hD_orth.dotProduct_mulVec_nonneg vdst
    have hrew : ((∑ i : Fin K, (Dnext (srcW i) : ℂ) * (star (v (srcW i)) * v (srcW i))) +
        (∑ j : Fin K, (Dnext (dstW j) : ℂ) * (star (v (dstW j)) * v (dstW j))) +
        (∑ i : Fin K, (Dnext (snkW i) : ℂ) * (star (v (snkW i)) * v (snkW i))) +
        ∑ w ∈ Finset.univ.filter (fun w => (¬∃ i, srcW i = w) ∧
          (¬∃ j, dstW j = w) ∧ (¬∃ i, snkW i = w)),
          (Dnext w : ℂ) * (star (v w) * v w)) -
      ((∑ i : Fin K, (Dprev (srcW i) : ℂ) *
          (star (∑ j : Fin K, (U j i : ℂ) * v (dstW j)) *
            (∑ j : Fin K, (U j i : ℂ) * v (dstW j)))) +
        (∑ j : Fin K, (Dprev (dstW j) : ℂ) * (star (v (snkW j)) * v (snkW j))) +
        (∑ i : Fin K, (0 : ℂ) * (star (v (srcW i)) * v (srcW i))) +
        ∑ w ∈ Finset.univ.filter (fun w => (¬∃ i, srcW i = w) ∧
          (¬∃ j, dstW j = w) ∧ (¬∃ i, snkW i = w)),
          (Dprev w : ℂ) * (star ((V *ᵥ v) w) * (V *ᵥ v) w)) =
      (∑ i : Fin K, (Dnext (srcW i) : ℂ) * (star (v (srcW i)) * v (srcW i))) +
      ((∑ j : Fin K, (Dnext (dstW j) : ℂ) * (star (v (dstW j)) * v (dstW j))) -
        (∑ i : Fin K, (Dprev (srcW i) : ℂ) *
          (star (∑ j : Fin K, (U j i : ℂ) * v (dstW j)) *
            (∑ j : Fin K, (U j i : ℂ) * v (dstW j))))) +
      (∑ i : Fin K, ((Dnext (snkW i) - Dprev (dstW i) : ℝ) : ℂ) *
        (star (v (snkW i)) * v (snkW i))) +
      (∑ w ∈ Finset.univ.filter (fun w => (¬∃ i, srcW i = w) ∧
          (¬∃ j, dstW j = w) ∧ (¬∃ i, snkW i = w)),
        ((Dnext w - Dprev w : ℝ) : ℂ) * (star (v w) * v w)) := by
      have hzero : (∑ i : Fin K, (0 : ℂ) * (star (v (srcW i)) * v (srcW i))) = 0 := by simp
      have hcomp_prev : (∑ w ∈ Finset.univ.filter (fun w => (¬∃ i, srcW i = w) ∧
            (¬∃ j, dstW j = w) ∧ (¬∃ i, snkW i = w)),
            (Dprev w : ℂ) * (star ((V *ᵥ v) w) * (V *ᵥ v) w)) =
          ∑ w ∈ Finset.univ.filter (fun w => (¬∃ i, srcW i = w) ∧
            (¬∃ j, dstW j = w) ∧ (¬∃ i, snkW i = w)),
            (Dprev w : ℂ) * (star (v w) * v w) :=
        Finset.sum_congr rfl (fun w hw => by
          have h := (Finset.mem_filter.mp hw).2
          rw [hVv_comp _ w h.1 h.2.1 h.2.2])
      have hsub2 : (∑ i : Fin K, (Dnext (snkW i) : ℂ) * (star (v (snkW i)) * v (snkW i))) -
          (∑ j : Fin K, (Dprev (dstW j) : ℂ) * (star (v (snkW j)) * v (snkW j))) =
          ∑ i : Fin K, ((Dnext (snkW i) - Dprev (dstW i) : ℝ) : ℂ) *
            (star (v (snkW i)) * v (snkW i)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by push_cast; ring)
      have hsub3 : (∑ w ∈ Finset.univ.filter (fun w => (¬∃ i, srcW i = w) ∧
              (¬∃ j, dstW j = w) ∧ (¬∃ i, snkW i = w)),
              (Dnext w : ℂ) * (star (v w) * v w)) -
          (∑ w ∈ Finset.univ.filter (fun w => (¬∃ i, srcW i = w) ∧
              (¬∃ j, dstW j = w) ∧ (¬∃ i, snkW i = w)),
              (Dprev w : ℂ) * (star (v w) * v w)) =
          ∑ w ∈ Finset.univ.filter (fun w => (¬∃ i, srcW i = w) ∧
              (¬∃ j, dstW j = w) ∧ (¬∃ i, snkW i = w)),
            ((Dnext w - Dprev w : ℝ) : ℂ) * (star (v w) * v w) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun w _ => by push_cast; ring)
      rw [hzero, hcomp_prev, ← hsub2, ← hsub3]; ring
    rw [hrew, hterm_dst]
    exact add_nonneg (add_nonneg (add_nonneg h1_nn h4_nn) h2_nn) h3_nn
  -- 3. Vector action on `vin`
  refine ⟨hV_unit, hV_psd, fun x y => ?_⟩
  intro vin
  ext w
  rcases w with r | c | cw
  · have h1 : ¬∃ i, srcW i = .inl r := by rintro ⟨i, hi⟩; cases hi
    have h2 : ¬∃ j, dstW j = .inl r := by rintro ⟨j, hj⟩; cases hj
    have h3 : ¬∃ i, snkW i = .inl r := by rintro ⟨i, hi⟩; cases hi
    rw [hVv_comp vin (.inl r) h1 h2 h3]
  · by_cases hsrc : ∃ i, src i = c
    · obtain ⟨i₀, rfl⟩ := hsrc
      rw [hVv_src vin i₀]
      have hvin_dst : ∀ j : Fin K, vin (dstW j) = (x j : ℂ) := fun j => by
        dsimp only [vin, dstW]
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'
          have hne : dst j' ≠ dst j := fun h => hj' (hdst_inj h)
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp_rw [hvin_dst]
      change (∑ j : Fin K, (U j i₀ : ℂ) * (x j : ℂ)) =
        ∑ i : Fin K, if src i = src i₀ then ((∑ j : Fin K, U j i * x j : ℝ) : ℂ) else 0
      symm
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i' _ hi'
        have hne : src i' ≠ src i₀ := fun h => hi' (hsrc_inj h)
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · have h1 : ¬∃ i, srcW i = .inr (.inl c) :=
        fun ⟨i, hi⟩ => hsrc ⟨i, Sum.inl.inj (Sum.inr.inj hi)⟩
      have h3 : ¬∃ i, snkW i = .inr (.inl c) := by rintro ⟨i, hi⟩; cases hi
      have hRHS : (∑ i : Fin K,
          if src i = c then ((∑ j : Fin K, U j i * x j : ℝ) : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero (fun i _ => by
          have hne : src i ≠ c := fun h => hsrc ⟨i, h⟩
          simp [hne])
      change (V *ᵥ vin) (.inr (.inl c)) =
        ∑ i : Fin K, if src i = c then ((∑ j : Fin K, U j i * x j : ℝ) : ℂ) else 0
      rw [hRHS]
      by_cases hdst : ∃ j, dst j = c
      · obtain ⟨j₀, rfl⟩ := hdst
        rw [hVv_dst vin j₀]
      · have h2 : ¬∃ j, dstW j = .inr (.inl c) :=
          fun ⟨j, hj⟩ => hdst ⟨j, Sum.inl.inj (Sum.inr.inj hj)⟩
        rw [hVv_comp vin (.inr (.inl c)) h1 h2 h3]
        dsimp only [vin]
        exact Finset.sum_eq_zero (fun j _ => by
          have hne : dst j ≠ c := fun h => hdst ⟨j, h⟩
          simp [hne])
  · have h1 : ¬∃ i, srcW i = .inr (.inr cw) := by rintro ⟨i, hi⟩; cases hi
    have h2 : ¬∃ j, dstW j = .inr (.inr cw) := by rintro ⟨j, hj⟩; cases hj
    by_cases hsnk : ∃ i, src i = cw
    · obtain ⟨i₀, rfl⟩ := hsnk
      rw [hVv_snk vin i₀]
      dsimp only [vin, srcW]
      exact Finset.sum_eq_zero (fun j _ => by simp [Ne.symm (hdisj i₀ j)])
    · have h3 : ¬∃ i, snkW i = .inr (.inr cw) :=
        fun ⟨i, hi⟩ => hsnk ⟨i, Sum.inr.inj (Sum.inr.inj hi)⟩
      rw [hVv_comp vin (.inr (.inr cw)) h1 h2 h3]

/-! ### Part 5: Universal `moveUnitary` Theorem -/

/-- Helper: conjugate PSD matrix by matrix `R` (`Rᴴ * A * R` is PSD). -/
public lemma conj_posSemidef {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (R : Matrix ι ι ℂ) :
    (Rᴴ * A * R).PosSemidef :=
  hA.conjTranspose_mul_mul_same R

public lemma rot_build_exists {M : ℕ} (f g : Fin M → ℝ) (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r) :
    ∃ c s_ : Fin M → ℝ, (∀ r, c r ^ 2 + s_ r ^ 2 = 1) ∧
      (∀ r, c r * Real.sqrt (f r + g r) = Real.sqrt (f r)) ∧
      (∀ r, s_ r * Real.sqrt (f r + g r) = Real.sqrt (g r)) := by
  let c : Fin M → ℝ := fun r =>
    if f r + g r = 0 then 1 else Real.sqrt (f r) / Real.sqrt (f r + g r)
  let s_ : Fin M → ℝ := fun r =>
    if f r + g r = 0 then 0 else Real.sqrt (g r) / Real.sqrt (f r + g r)
  refine ⟨c, s_, fun r => ?_, fun r => ?_, fun r => ?_⟩
  · dsimp only [c, s_]; split_ifs with h0
    · norm_num
    · have hpos : 0 < f r + g r := lt_of_le_of_ne (add_nonneg (hf r) (hg r)) (Ne.symm h0)
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (hf r), Real.sq_sqrt (hg r),
        Real.sq_sqrt hpos.le, div_self hpos.ne']
  · dsimp only [c]; split_ifs with h0
    · have hf0 : f r = 0 := by linarith [hf r, hg r]
      rw [h0, hf0]; simp
    · have hpos : 0 < f r + g r := lt_of_le_of_ne (add_nonneg (hf r) (hg r)) (Ne.symm h0)
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'
  · dsimp only [s_]; split_ifs with h0
    · have hg0 : g r = 0 := by linarith [hf r, hg r]
      rw [h0, hg0]; simp
    · have hpos : 0 < f r + g r := lt_of_le_of_ne (add_nonneg (hf r) (hg r)) (Ne.symm h0)
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'


end Papers.arxiv_2507_04015
