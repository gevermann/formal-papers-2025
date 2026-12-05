module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac H. Kim, Tuomas Laakkonen, "Any
   Clifford+T circuit can be controlled with constant T-depth overhead", arXiv:2512.24982,
   https://arxiv.org/abs/2512.24982. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24982.ControlledCNOT

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Toggle Detection for Parallel Controlled Hermitian Unitaries (Lemma 3)

This module formalizes Lemma 3 (`thm:togglehermitian`) of Section 3.2 of Isaac H. Kim and
Tuomas Laakkonen, *"Any Clifford+T circuit can be controlled with constant T-depth overhead"*
(`arXiv:2512.24982`): toggle detection implements `m` parallel copies of `c(V)` for any Hermitian
unitary `V` (`V * V = 1`) in `c(V)`-depth `≤ 2` with `m` borrowed ancillas (count `= 2m`) or
`c(V)`-depth `≤ 4` without ancillas (count `≤ 2m`).

## Main results

- `toggle_detection_single`: single-target toggle detection identity.
- `toggle_hermitian_list_borrowed_opt`, `toggle_hermitian_list_no_ancilla`: disjoint-target list
  versions of Lemma 3.
- `toggle_hermitian_borrowed`, `toggle_hermitian_no_ancilla`: Lemma 3 (`thm:togglehermitian`).
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

/-! ### Toggle detection and commutation helpers -/

private lemma place_consEmb_apply {r N : ℕ} (V : Gate r) (q : Fin N)
    (t : Fin r ↪ Fin N) (hq : ∀ i, t i ≠ q) (y x : Fin N → Bool) :
    (place (consEmb q t hq) (controlledUnitary V) : Matrix _ _ ℂ) y x =
      if ∀ j, (¬∃ i, t i = j) → y j = x j then
        if x q then (V : Matrix _ _ ℂ) (y ∘ t) (x ∘ t)
        else if y ∘ t = x ∘ t then 1 else 0
      else 0 := by
  rw [place_apply, controlledUnitary_apply]
  have hcomp (z : Fin N → Bool) : (z ∘ consEmb q t hq) ∘ Fin.succ = z ∘ t := rfl
  simp only [Function.comp_apply, consEmb_zero, hcomp]
  have hiff : ((∀ j, (¬∃ i : Fin (r + 1), consEmb q t hq i = j) → y j = x j) ∧ y q = x q) ↔
      ∀ j, (¬∃ i : Fin r, t i = j) → y j = x j := by
    constructor
    · rintro ⟨hoff, hqEq⟩ j hj
      by_cases hjq : j = q
      · subst hjq; exact hqEq
      · exact hoff j fun ⟨i, hi⟩ ↦
          Fin.cases (fun hi0 ↦ hjq hi0.symm) (fun i' hi' ↦ hj ⟨i', hi'⟩) i hi
    · intro hall
      exact ⟨fun j hj ↦ hall j fun ⟨i', hi'⟩ ↦ hj ⟨i'.succ, hi'⟩,
        hall q fun ⟨i', hi'⟩ ↦ hq i' hi'⟩
  by_cases h1 : ∀ j, (¬∃ i : Fin (r + 1), consEmb q t hq i = j) → y j = x j
  · by_cases h2 : y q = x q
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun hall ↦ h2 (hiff.mpr hall).2)]
  · rw [ite_eq_right h1, ite_eq_right (fun hall ↦ h1 (hiff.mpr hall).1)]

private lemma mul_placedCNOT_apply {N : ℕ} (c b : Fin N) (hcb : c ≠ b)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (y x : Fin N → Bool) :
    (M * (placedCNOT c b hcb).matrix.1) y x =
      M y (Function.update x b (x b ^^ x c)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update x b (x b ^^ x c))]
  · rw [placedCNOT_matrix_apply, ite_eq_left rfl, mul_one]
  · intro z _ hz
    rw [placedCNOT_matrix_apply, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma placedCNOT_mul_apply {N : ℕ} (c b : Fin N) (hcb : c ≠ b)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (y x : Fin N → Bool) :
    ((placedCNOT c b hcb).matrix.1 * M) y x =
      M (Function.update y b (y b ^^ y c)) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update y b (y b ^^ y c))]
  · rw [placedCNOT_matrix_apply]
    have hy : y = Function.update (Function.update y b (y b ^^ y c)) b
        ((Function.update y b (y b ^^ y c)) b ^^ (Function.update y b (y b ^^ y c)) c) := by
      funext j
      by_cases hjb : j = b
      · subst hjb; simp [Function.update_of_ne hcb]
      · simp [Function.update_of_ne hjb]
    rw [ite_eq_left hy, one_mul]
  · intro z _ hz
    rw [placedCNOT_matrix_apply]
    have hne : y ≠ Function.update z b (z b ^^ z c) := fun h ↦ hz (by
      funext j
      by_cases hjb : j = b
      · subst hjb
        have h1 := congrFun h j
        have h2 := congrFun h c
        simp only [Function.update_self, Function.update_of_ne hcb] at h1 h2
        simp [h1, h2]
      · have h1 := congrFun h j
        simp only [Function.update_of_ne hjb] at h1
        simp [Function.update_of_ne hjb, h1])
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Single-target toggle-detection unitary identity (`main.tex:267-269`):
for any Hermitian unitary `V : Gate r` (`V * V = 1`),
`c_b(V)_t · CNOT_{c, b} · c_b(V)_t · CNOT_{c, b} = c_c(V)_t`. -/
theorem toggle_detection_single {r N : ℕ} (V : Gate r) (hV : V * V = 1)
    (c b : Fin N) (hcb : c ≠ b) (t : Fin r ↪ Fin N)
    (hc : ∀ i, t i ≠ c) (hb : ∀ i, t i ≠ b) :
    place (consEmb b t hb) (controlledUnitary V) * (placedCNOT c b hcb).matrix *
      place (consEmb b t hb) (controlledUnitary V) * (placedCNOT c b hcb).matrix =
      place (consEmb c t hc) (controlledUnitary V) := by
  have hV_mul : V.1 * V.1 = 1 := by
    simpa [Submonoid.coe_mul] using congrArg Subtype.val hV
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, mul_placedCNOT_apply, Submonoid.coe_mul, Matrix.mul_apply]
  let x1 : Fin N → Bool := Function.update x b (x b ^^ x c)
  have hx1_off (j : Fin N) (hj : j ≠ b) : x1 j = x j := Function.update_of_ne hj _ _
  have hx1_b : x1 b = (x b ^^ x c) := Function.update_self _ _ _
  have hx1_t : x1 ∘ t = x ∘ t := funext fun i ↦ hx1_off (t i) (hb i)
  have hsum : (∑ z : Fin N → Bool,
      ((place (consEmb b t hb) (controlledUnitary V) * (placedCNOT c b hcb).matrix :
        unitaryGroup _ ℂ) : Matrix _ _ ℂ) y z *
      (place (consEmb b t hb) (controlledUnitary V) : Matrix _ _ ℂ) z x1) =
      if ∀ j, (¬∃ i, t i = j) → y j = x j then
        ∑ u : Fin r → Bool,
          (if x b then (V : Matrix _ _ ℂ) (y ∘ t) u else if y ∘ t = u then 1 else 0) *
          (if x b ^^ x c then (V : Matrix _ _ ℂ) u (x ∘ t) else if u = x ∘ t then 1 else 0)
      else 0 := by
    have hstep (z : Fin N → Bool) :
        ((place (consEmb b t hb) (controlledUnitary V) * (placedCNOT c b hcb).matrix :
          unitaryGroup _ ℂ) : Matrix _ _ ℂ) y z *
        (place (consEmb b t hb) (controlledUnitary V) : Matrix _ _ ℂ) z x1 =
        if (∀ j, (¬∃ i, t i = j) → y j = x j) ∧
            (∀ j, (¬∃ i, t i = j) → z j = x1 j) then
          (if x b then (V : Matrix _ _ ℂ) (y ∘ t) (z ∘ t) else if y ∘ t = z ∘ t then 1 else 0) *
          (if x b ^^ x c then (V : Matrix _ _ ℂ) (z ∘ t) (x ∘ t)
            else if z ∘ t = x ∘ t then 1 else 0)
        else 0 := by
      rw [Submonoid.coe_mul, mul_placedCNOT_apply, place_consEmb_apply, place_consEmb_apply]
      let z1 : Fin N → Bool := Function.update z b (z b ^^ z c)
      change (if ∀ j, (¬∃ i, t i = j) → y j = z1 j then
          if z1 b then (V : Matrix _ _ ℂ) (y ∘ t) (z1 ∘ t)
          else if y ∘ t = z1 ∘ t then 1 else 0 else 0) *
        (if ∀ j, (¬∃ i, t i = j) → z j = x1 j then
          if x1 b then (V : Matrix _ _ ℂ) (z ∘ t) (x1 ∘ t)
          else if z ∘ t = x1 ∘ t then 1 else 0 else 0) = _
      have hz1_t : z1 ∘ t = z ∘ t := funext fun i ↦ Function.update_of_ne (hb i) _ _
      by_cases hz : ∀ j, (¬∃ i, t i = j) → z j = x1 j
      · have hz_c : z c = x c := by rw [hz c (fun ⟨i, hi⟩ ↦ hc i hi), hx1_off c hcb]
        have hz_b : z b = (x b ^^ x c) := by rw [hz b (fun ⟨i, hi⟩ ↦ hb i hi), hx1_b]
        have hz1_b : z1 b = x b := by
          simp only [z1, Function.update_self, hz_b, hz_c]; cases x b <;> cases x c <;> rfl
        have hz1_eq_x : ∀ j, (¬∃ i, t i = j) → z1 j = x j := by
          intro j hj
          by_cases hjb : j = b
          · subst hjb; exact hz1_b
          · simp only [z1, Function.update_of_ne hjb]; rw [hz j hj, hx1_off j hjb]
        have hy_iff : (∀ j, (¬∃ i, t i = j) → y j = z1 j) ↔
            ∀ j, (¬∃ i, t i = j) → y j = x j :=
          ⟨fun h j hj ↦ (h j hj).trans (hz1_eq_x j hj),
           fun h j hj ↦ (h j hj).trans (hz1_eq_x j hj).symm⟩
        rw [ite_eq_left hz, if_congr hy_iff rfl rfl]
        by_cases hyx : ∀ j, (¬∃ i, t i = j) → y j = x j
        · rw [ite_eq_left hyx, ite_eq_left (And.intro hyx hz), hz1_b, hz1_t, hx1_b, hx1_t]
        · rw [ite_eq_right hyx, zero_mul, ite_eq_right (fun h ↦ hyx h.1)]
      · rw [ite_eq_right hz, mul_zero, ite_eq_right (fun h ↦ hz h.2)]
    simp_rw [hstep]
    by_cases hyx : ∀ j, (¬∃ i, t i = j) → y j = x j
    · rw [ite_eq_left hyx]
      let mkZ (u : Fin r → Bool) : Fin N → Bool :=
        fun j ↦ if h : ∃ i, t i = j then u (Classical.choose h) else x1 j
      have hmkZ_t (u : Fin r → Bool) : mkZ u ∘ t = u := by
        funext i
        simp only [Function.comp_apply, mkZ]
        have hex : ∃ i', t i' = t i := ⟨i, rfl⟩
        rw [dite_eq_left hex]
        exact congrArg u (t.injective (Classical.choose_spec hex))
      have hmkZ_off (u : Fin r → Bool) : ∀ j, (¬∃ i, t i = j) → mkZ u j = x1 j := by
        intro j hj; simp [mkZ, hj]
      have hmkZ_inj : Function.Injective mkZ := fun u₁ u₂ h ↦ by
        rw [← hmkZ_t u₁, ← hmkZ_t u₂, h]
      rw [← Finset.sum_subset (s₁ := Finset.univ.image mkZ) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ hmkZ_inj h)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [ite_eq_left ⟨hyx, hmkZ_off u⟩, hmkZ_t u]
      · intro z _ hz
        have hnot : ¬∀ j, (¬∃ i, t i = j) → z j = x1 j := fun hoff ↦ by
          refine hz (Finset.mem_image.mpr ⟨z ∘ t, Finset.mem_univ _, funext fun j ↦ ?_⟩)
          simp only [mkZ]
          by_cases hj : ∃ i, t i = j
          · rw [dite_eq_left hj, Function.comp_apply, Classical.choose_spec hj]
          · rw [dite_eq_right hj, (hoff j hj).symm]
        exact ite_eq_right (fun h ↦ hnot h.2)
    · rw [ite_eq_right hyx]
      exact Finset.sum_eq_zero fun z _ ↦ ite_eq_right (fun h ↦ hyx h.1)
  rw [hsum, place_consEmb_apply]
  by_cases hyx : ∀ j, (¬∃ i, t i = j) → y j = x j
  · rw [ite_eq_left hyx, ite_eq_left hyx]
    cases hxc : x c <;> cases hxb : x b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
      rw [Finset.sum_eq_single (x ∘ t)]
      · by_cases h : y ∘ t = x ∘ t <;> simp [h]
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [↓reduceIte, Bool.xor_false]
      have h1 := congrFun (congrFun hV_mul (y ∘ t)) (x ∘ t)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      exact h1
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      rw [Finset.sum_eq_single (y ∘ t)]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [↓reduceIte, Bool.true_xor]
      rw [Finset.sum_eq_single (x ∘ t)]
      · simp
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hyx, ite_eq_right hyx]

/-- `placedCNOT c b` commutes with `c_q(V)_t` whenever `b ≠ q`, `b ∉ range t`, `c ∉ range t`. -/
theorem cnot_commute_controlled {r N : ℕ} (V : Gate r) (c b q : Fin N) (hcb : c ≠ b)
    (t : Fin r ↪ Fin N) (hq : ∀ i, t i ≠ q) (hbt : ∀ i, t i ≠ b) (hct : ∀ i, t i ≠ c)
    (hbq : b ≠ q) :
    (placedCNOT c b hcb).matrix * place (consEmb q t hq) (controlledUnitary V) =
      place (consEmb q t hq) (controlledUnitary V) * (placedCNOT c b hcb).matrix := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, placedCNOT_mul_apply, mul_placedCNOT_apply,
    place_consEmb_apply, place_consEmb_apply]
  have hyt : Function.update y b (y b ^^ y c) ∘ t = y ∘ t :=
    funext fun i ↦ Function.update_of_ne (hbt i) _ _
  have hxt : Function.update x b (x b ^^ x c) ∘ t = x ∘ t :=
    funext fun i ↦ Function.update_of_ne (hbt i) _ _
  have hxq : Function.update x b (x b ^^ x c) q = x q := Function.update_of_ne hbq.symm _ _
  rw [hyt, hxt, hxq]
  have hiff : (∀ j, (¬∃ i, t i = j) → Function.update y b (y b ^^ y c) j = x j) ↔
      ∀ j, (¬∃ i, t i = j) → y j = Function.update x b (x b ^^ x c) j := by
    constructor
    · intro h j hj
      by_cases hjb : j = b
      · subst hjb
        have hb1 := h j hj
        have hc1 := h c (fun ⟨i, hi⟩ ↦ hct i hi)
        simp only [Function.update_self, Function.update_of_ne hcb] at hb1 hc1 ⊢
        rw [← hc1, ← hb1]; cases y j <;> cases y c <;> rfl
      · simpa [Function.update_of_ne hjb] using h j hj
    · intro h j hj
      by_cases hjb : j = b
      · subst hjb
        have hb1 := h j hj
        have hc1 := h c (fun ⟨i, hi⟩ ↦ hct i hi)
        simp only [Function.update_self, Function.update_of_ne hcb] at hb1 hc1 ⊢
        rw [hc1, hb1]; cases x j <;> cases x c <;> rfl
      · simpa [Function.update_of_ne hjb] using h j hj
  exact if_congr hiff rfl rfl

/-- Two CNOTs sharing control `c` and having distinct targets `b₁ ≠ b₂` commute. -/
theorem placedCNOT_commute_same_ctrl {N : ℕ} (c b₁ b₂ : Fin N) (h₁ : c ≠ b₁) (h₂ : c ≠ b₂)
    (h12 : b₁ ≠ b₂) :
    (placedCNOT c b₁ h₁).matrix * (placedCNOT c b₂ h₂).matrix =
      (placedCNOT c b₂ h₂).matrix * (placedCNOT c b₁ h₁).matrix := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_placedCNOT_apply, mul_placedCNOT_apply,
    placedCNOT_matrix_apply, placedCNOT_matrix_apply]
  have h1 : Function.update (Function.update x b₂ (x b₂ ^^ x c)) b₁
      (Function.update x b₂ (x b₂ ^^ x c) b₁ ^^ Function.update x b₂ (x b₂ ^^ x c) c) =
      Function.update (Function.update x b₁ (x b₁ ^^ x c)) b₂
        (Function.update x b₁ (x b₁ ^^ x c) b₂ ^^ Function.update x b₁ (x b₁ ^^ x c) c) := by
    funext j
    by_cases hj1 : j = b₁
    · subst hj1; simp [Function.update_of_ne h12, Function.update_of_ne h₂]
    · by_cases hj2 : j = b₂
      · subst hj2; simp [Function.update_of_ne (Ne.symm h12), Function.update_of_ne h₁]
      · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
  rw [h1]

/-- Two controlled unitaries `c_{q₁}(V₁)_{t₁}` and `c_{q₂}(V₂)_{t₂}` commute whenever their target
ranges are disjoint and neither control lies in the other's target range (in particular, when
`q₁ = q₂`). -/
theorem controlled_commute_of_disjoint_targets {r₁ r₂ N : ℕ} (V₁ : Gate r₁) (V₂ : Gate r₂)
    (q₁ q₂ : Fin N) (t₁ : Fin r₁ ↪ Fin N) (t₂ : Fin r₂ ↪ Fin N)
    (hq₁ : ∀ i, t₁ i ≠ q₁) (hq₂ : ∀ i, t₂ i ≠ q₂)
    (hdisj : ∀ i₁ i₂, t₁ i₁ ≠ t₂ i₂) (hq₁t₂ : ∀ i₂, t₂ i₂ ≠ q₁) (hq₂t₁ : ∀ i₁, t₁ i₁ ≠ q₂) :
    place (consEmb q₁ t₁ hq₁) (controlledUnitary V₁) *
      place (consEmb q₂ t₂ hq₂) (controlledUnitary V₂) =
    place (consEmb q₂ t₂ hq₂) (controlledUnitary V₂) *
      place (consEmb q₁ t₁ hq₁) (controlledUnitary V₁) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [place_consEmb_apply]
  let z₁ : Fin N → Bool := fun j ↦ if ∃ i, t₁ i = j then x j else y j
  let z₂ : Fin N → Bool := fun j ↦ if ∃ i, t₂ i = j then x j else y j
  have hiff1 (z : Fin N → Bool) :
      ((∀ j, (¬∃ i, t₁ i = j) → y j = z j) ∧ (∀ j, (¬∃ i, t₂ i = j) → z j = x j)) ↔
      ((∀ j, (¬∃ i, t₁ i = j) → (¬∃ i, t₂ i = j) → y j = x j) ∧ z = z₁) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj1 hj2 ↦ (h1 j hj1).trans (h2 j hj2), funext fun j ↦ ?_⟩
      by_cases hj1 : ∃ i, t₁ i = j
      · obtain ⟨i₁, rfl⟩ := hj1
        have hj2 : ¬∃ i₂, t₂ i₂ = t₁ i₁ := fun ⟨i₂, hi₂⟩ ↦ hdisj i₁ i₂ hi₂.symm
        simp [z₁, h2 _ hj2]
      · simp [z₁, hj1, (h1 j hj1).symm]
    · rintro ⟨hoff, rfl⟩
      refine ⟨fun j hj1 ↦ by simp [z₁, hj1], fun j hj2 ↦ ?_⟩
      by_cases hj1 : ∃ i, t₁ i = j
      · simp [z₁, hj1]
      · simp [z₁, hj1, hoff j hj1 hj2]
  have hiff2 (z : Fin N → Bool) :
      ((∀ j, (¬∃ i, t₂ i = j) → y j = z j) ∧ (∀ j, (¬∃ i, t₁ i = j) → z j = x j)) ↔
      ((∀ j, (¬∃ i, t₁ i = j) → (¬∃ i, t₂ i = j) → y j = x j) ∧ z = z₂) := by
    constructor
    · rintro ⟨h2, h1⟩
      refine ⟨fun j hj1 hj2 ↦ (h2 j hj2).trans (h1 j hj1), funext fun j ↦ ?_⟩
      by_cases hj2 : ∃ i, t₂ i = j
      · obtain ⟨i₂, rfl⟩ := hj2
        have hj1 : ¬∃ i₁, t₁ i₁ = t₂ i₂ := fun ⟨i₁, hi₁⟩ ↦ hdisj i₁ i₂ hi₁
        simp [z₂, h1 _ hj1]
      · simp [z₂, hj2, (h2 j hj2).symm]
    · rintro ⟨hoff, rfl⟩
      refine ⟨fun j hj2 ↦ by simp [z₂, hj2], fun j hj1 ↦ ?_⟩
      by_cases hj2 : ∃ i, t₂ i = j
      · simp [z₂, hj2]
      · simp [z₂, hj2, hoff j hj1 hj2]
  have hL : (∑ z : Fin N → Bool,
      (if ∀ j, (¬∃ i, t₁ i = j) → y j = z j then
        if z q₁ then (V₁ : Matrix _ _ ℂ) (y ∘ t₁) (z ∘ t₁) else if y ∘ t₁ = z ∘ t₁ then 1 else 0
      else 0) *
      (if ∀ j, (¬∃ i, t₂ i = j) → z j = x j then
        if x q₂ then (V₂ : Matrix _ _ ℂ) (z ∘ t₂) (x ∘ t₂) else if z ∘ t₂ = x ∘ t₂ then 1 else 0
      else 0)) =
      if ∀ j, (¬∃ i, t₁ i = j) → (¬∃ i, t₂ i = j) → y j = x j then
        (if x q₁ then (V₁ : Matrix _ _ ℂ) (y ∘ t₁) (x ∘ t₁) else if y ∘ t₁ = x ∘ t₁ then 1 else 0) *
        (if x q₂ then (V₂ : Matrix _ _ ℂ) (y ∘ t₂) (x ∘ t₂) else if y ∘ t₂ = x ∘ t₂ then 1 else 0)
      else 0 := by
    rw [Finset.sum_eq_single z₁]
    · by_cases hoff : ∀ j, (¬∃ i, t₁ i = j) → (¬∃ i, t₂ i = j) → y j = x j
      · obtain ⟨h1, h2⟩ := (hiff1 z₁).mpr ⟨hoff, rfl⟩
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hoff]
        have hz1q1 : z₁ q₁ = x q₁ := h2 q₁ (fun ⟨i₂, hi₂⟩ ↦ hq₁t₂ i₂ hi₂)
        have hz1t1 : z₁ ∘ t₁ = x ∘ t₁ := funext fun i ↦ by simp [z₁]
        have hz1t2 : z₁ ∘ t₂ = y ∘ t₂ := funext fun i ↦ by
          have : ¬∃ i₁, t₁ i₁ = t₂ i := fun ⟨i₁, hi₁⟩ ↦ hdisj i₁ i hi₁
          simp [z₁, this]
        rw [hz1q1, hz1t1, hz1t2]
      · rw [ite_eq_right hoff]
        by_cases h1 : ∀ j, (¬∃ i, t₁ i = j) → y j = z₁ j
        · by_cases h2 : ∀ j, (¬∃ i, t₂ i = j) → z₁ j = x j
          · exact absurd ((hiff1 z₁).mp ⟨h1, h2⟩).1 hoff
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    · intro z _ hz
      by_cases h1 : ∀ j, (¬∃ i, t₁ i = j) → y j = z j
      · by_cases h2 : ∀ j, (¬∃ i, t₂ i = j) → z j = x j
        · exact absurd ((hiff1 z).mp ⟨h1, h2⟩).2 hz
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ z₁) h
  have hR : (∑ z : Fin N → Bool,
      (if ∀ j, (¬∃ i, t₂ i = j) → y j = z j then
        if z q₂ then (V₂ : Matrix _ _ ℂ) (y ∘ t₂) (z ∘ t₂) else if y ∘ t₂ = z ∘ t₂ then 1 else 0
      else 0) *
      (if ∀ j, (¬∃ i, t₁ i = j) → z j = x j then
        if x q₁ then (V₁ : Matrix _ _ ℂ) (z ∘ t₁) (x ∘ t₁) else if z ∘ t₁ = x ∘ t₁ then 1 else 0
      else 0)) =
      if ∀ j, (¬∃ i, t₁ i = j) → (¬∃ i, t₂ i = j) → y j = x j then
        (if x q₂ then (V₂ : Matrix _ _ ℂ) (y ∘ t₂) (x ∘ t₂) else if y ∘ t₂ = x ∘ t₂ then 1 else 0) *
        (if x q₁ then (V₁ : Matrix _ _ ℂ) (y ∘ t₁) (x ∘ t₁) else if y ∘ t₁ = x ∘ t₁ then 1 else 0)
      else 0 := by
    rw [Finset.sum_eq_single z₂]
    · by_cases hoff : ∀ j, (¬∃ i, t₁ i = j) → (¬∃ i, t₂ i = j) → y j = x j
      · obtain ⟨h2, h1⟩ := (hiff2 z₂).mpr ⟨hoff, rfl⟩
        rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left hoff]
        have hz2q2 : z₂ q₂ = x q₂ := h1 q₂ (fun ⟨i₁, hi₁⟩ ↦ hq₂t₁ i₁ hi₁)
        have hz2t2 : z₂ ∘ t₂ = x ∘ t₂ := funext fun i ↦ by simp [z₂]
        have hz2t1 : z₂ ∘ t₁ = y ∘ t₁ := funext fun i ↦ by
          have : ¬∃ i₂, t₂ i₂ = t₁ i := fun ⟨i₂, hi₂⟩ ↦ hdisj i i₂ hi₂.symm
          simp [z₂, this]
        rw [hz2q2, hz2t2, hz2t1]
      · rw [ite_eq_right hoff]
        by_cases h2 : ∀ j, (¬∃ i, t₂ i = j) → y j = z₂ j
        · by_cases h1 : ∀ j, (¬∃ i, t₁ i = j) → z₂ j = x j
          · exact absurd ((hiff2 z₂).mp ⟨h2, h1⟩).1 hoff
          · rw [ite_eq_right h1, mul_zero]
        · rw [ite_eq_right h2, zero_mul]
    · intro z _ hz
      by_cases h2 : ∀ j, (¬∃ i, t₂ i = j) → y j = z j
      · by_cases h1 : ∀ j, (¬∃ i, t₁ i = j) → z j = x j
        · exact absurd ((hiff2 z).mp ⟨h2, h1⟩).2 hz
        · rw [ite_eq_right h1, mul_zero]
      · rw [ite_eq_right h2, zero_mul]
    · intro h; exact absurd (Finset.mem_univ z₂) h
  rw [hL, hR]
  split_ifs <;> simp [mul_comm]

/-! ### Lemma 3 (`thm:togglehermitian`): General disjoint-target and register forms -/

/-- General list-based borrowed-ancilla toggle detection (with optional extra target `extra`
disjoint from all borrowed pairs, placed in parallel in the first `c(V)` layer). -/
theorem toggle_hermitian_list_borrowed_opt {r N : ℕ} (V : Gate r) (hV : V * V = 1)
    {B G : Set (Σ k, Gate k)} (hcnot : cnotGateSet ⊆ B) (hdisjG : Disjoint cnotGateSet G)
    (cV : Circuit (r + 1)) (hcV_over : Circuit.IsOver B cV)
    (hcV_mat : Circuit.matrix cV = controlledUnitary V)
    (c : Fin N) (pairs : List (Fin N × (Fin r ↪ Fin N)))
    (hvalid : ∀ p ∈ pairs, c ≠ p.1 ∧ (∀ i, p.2 i ≠ c) ∧ (∀ i, p.2 i ≠ p.1))
    (hpw : pairs.Pairwise fun p q ↦
      p.1 ≠ q.1 ∧ (∀ i, p.2 i ≠ q.1) ∧ (∀ i, q.2 i ≠ p.1) ∧ (∀ i j, p.2 i ≠ q.2 j))
    (extra : Option (Fin r ↪ Fin N))
    (hextra : ∀ t₀ ∈ extra, (∀ i, t₀ i ≠ c) ∧
      ∀ p ∈ pairs, (∀ i, t₀ i ≠ p.1) ∧ (∀ i j, t₀ i ≠ p.2 j)) :
    ∃ W : Circuit N,
      Circuit.IsOver B W ∧
      Circuit.matrix W =
        (pairs.attach.map fun x ↦
          place (consEmb c x.1.2 (hvalid x.1 x.2).2.1) (controlledUnitary V)).prod *
        (if h : extra.isSome then
          place (consEmb c (extra.get h) (hextra _ (Option.get_mem h)).1) (controlledUnitary V)
        else 1) ∧
      gateDepth G W ≤ 2 * gateDepth G cV ∧
      gateCount G W = (2 * pairs.length + extra.toList.length) * gateCount G cV ∧
      (∀ g ∈ W, ∀ i, g.wires i = c ∨
        (∃ p ∈ pairs, g.wires i = p.1 ∨ ∃ j, p.2 j = g.wires i) ∨
        (∃ t₀ ∈ extra, ∃ j, t₀ j = g.wires i)) := by
  let Lcnot : Circuit N :=
    pairs.attach.map fun x ↦ placedCNOT c x.1.1 (hvalid x.1 x.2).1
  let LcV : Circuit N :=
    (pairs.attach.map fun x ↦ cV.mapWires (consEmb x.1.1 x.1.2 (hvalid x.1 x.2).2.2)).flatten
  let Lextra : Circuit N :=
    if h : extra.isSome then
      cV.mapWires (consEmb c (extra.get h) (hextra _ (Option.get_mem h)).1)
    else []
  have hLextra_none (h : extra = none) : Lextra = [] := by
    simp [Lextra, h]
  have hLextra_some {t₀ : Fin r ↪ Fin N} (h : extra = some t₀) :
      Lextra = cV.mapWires (consEmb c t₀ (hextra t₀ (by simp [h])).1) := by
    subst h; rfl
  let W : Circuit N := Lcnot ++ (LcV ++ Lextra) ++ Lcnot ++ LcV
  have hLcnot_over : Circuit.IsOver cnotGateSet Lcnot := by
    intro g hg
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hg
    exact placedCNOT_mem_cnot _ _ _
  have hLcV_over : Circuit.IsOver B LcV := by
    intro g hg
    obtain ⟨C, hC, hgC⟩ := List.mem_flatten.mp hg
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hC
    exact isOver_mapWires _ hcV_over g hgC
  have hLextra_over : Circuit.IsOver B Lextra := by
    cases hex : extra with
    | none => rw [hLextra_none hex]; exact isOver_nil _
    | some t₀ => rw [hLextra_some hex]; exact isOver_mapWires _ hcV_over
  have hW_over : Circuit.IsOver B W :=
    isOver_append (isOver_append (isOver_append (isOver_mono hcnot hLcnot_over)
      (isOver_append hLcV_over hLextra_over)) (isOver_mono hcnot hLcnot_over)) hLcV_over
  -- Disjointness of subcircuits inside `LcV`.
  have hLcV_depth : gateDepth G LcV ≤ gateDepth G cV := by
    refine gateDepth_flatten_disjoint G _ ?_ ?_
    · rw [List.pairwise_map]
      have hpw_att : pairs.attach.Pairwise fun a b ↦
          a.1.1 ≠ b.1.1 ∧ (∀ i, a.1.2 i ≠ b.1.1) ∧ (∀ i, b.1.2 i ≠ a.1.1) ∧
            (∀ i j, a.1.2 i ≠ b.1.2 j) := by
        have h' : (pairs.attach.map fun x ↦ x.1).Pairwise (fun p q ↦
            p.1 ≠ q.1 ∧ (∀ i, p.2 i ≠ q.1) ∧ (∀ i, q.2 i ≠ p.1) ∧ (∀ i j, p.2 i ≠ q.2 j)) := by
          have hval : pairs.attach.map (fun x ↦ x.1) = pairs := by
            have := List.attach_map_val (l := pairs) (f := id)
            simpa only [id_eq, List.map_id] using this
          rw [hval]
          exact hpw
        exact List.pairwise_map.mp h'
      refine hpw_att.imp ?_
      rintro ⟨⟨b₁, t₁⟩, h₁⟩ ⟨⟨b₂, t₂⟩, h₂⟩ ⟨hbb, ht1b2, ht2b1, ht12⟩ g₁ hg₁ g₂ hg₂ i₁ i₂ heq
      obtain ⟨g₁', _, rfl⟩ := List.mem_map.mp hg₁
      obtain ⟨g₂', _, rfl⟩ := List.mem_map.mp hg₂
      change consEmb b₁ t₁ (hvalid (b₁, t₁) h₁).2.2 (g₁'.wires i₁) =
        consEmb b₂ t₂ (hvalid (b₂, t₂) h₂).2.2 (g₂'.wires i₂) at heq
      generalize g₁'.wires i₁ = w₁ at heq
      generalize g₂'.wires i₂ = w₂ at heq
      revert heq
      refine Fin.cases (fun heq ↦ ?_) (fun a₁ heq ↦ ?_) w₁
      · revert heq
        refine Fin.cases (fun h ↦ hbb h) (fun a₂ h ↦ ht2b1 a₂ h.symm) w₂
      · revert heq
        refine Fin.cases (fun h ↦ ht1b2 a₁ h) (fun a₂ h ↦ ht12 a₁ a₂ h) w₂
    · intro C hC
      obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hC
      rw [gateDepth_mapWires]
  have hLextra_depth : gateDepth G (LcV ++ Lextra) ≤ gateDepth G cV := by
    cases hex : extra with
    | none => rw [hLextra_none hex, List.append_nil]; exact hLcV_depth
    | some t₀ =>
      have hdisj_ex : ∀ g₁ ∈ LcV, ∀ g₂ ∈ Lextra, ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂ := by
        intro g₁ hg₁ g₂ hg₂ i₁ i₂ heq
        obtain ⟨C, hC, hg₁C⟩ := List.mem_flatten.mp hg₁
        obtain ⟨⟨⟨b, t⟩, hp⟩, _, rfl⟩ := List.mem_map.mp hC
        obtain ⟨g₁', _, rfl⟩ := List.mem_map.mp hg₁C
        rw [hLextra_some hex] at hg₂
        obtain ⟨g₂', _, rfl⟩ := List.mem_map.mp hg₂
        obtain ⟨ht₀c, ht₀p⟩ := hextra t₀ (by simp [hex])
        obtain ⟨ht₀b, ht₀t⟩ := ht₀p (b, t) hp
        obtain ⟨hcb, htc, _⟩ := hvalid (b, t) hp
        change consEmb b t (hvalid (b, t) hp).2.2 (g₁'.wires i₁) =
          consEmb c t₀ ht₀c (g₂'.wires i₂) at heq
        generalize g₁'.wires i₁ = w₁ at heq
        generalize g₂'.wires i₂ = w₂ at heq
        revert heq
        refine Fin.cases (fun heq ↦ ?_) (fun a₁ heq ↦ ?_) w₁
        · revert heq
          refine Fin.cases (fun h ↦ hcb h.symm) (fun a₂ h ↦ ht₀b a₂ h.symm) w₂
        · revert heq
          refine Fin.cases (fun h ↦ htc a₁ h) (fun a₂ h ↦ ht₀t a₂ a₁ h.symm) w₂
      refine le_trans (gateDepth_append_disjoint G hdisj_ex) (max_le hLcV_depth ?_)
      rw [hLextra_some hex, gateDepth_mapWires]
  have hW_depth : gateDepth G W ≤ 2 * gateDepth G cV := by
    have hc0 : gateDepth G Lcnot = 0 := gateDepth_eq_zero_of_disjoint hLcnot_over hdisjG
    have h1 := gateDepth_append_le G (Lcnot ++ (LcV ++ Lextra) ++ Lcnot) LcV
    have h2 := gateDepth_append_le G (Lcnot ++ (LcV ++ Lextra)) Lcnot
    have h3 := gateDepth_append_le G Lcnot (LcV ++ Lextra)
    change gateDepth G (Lcnot ++ (LcV ++ Lextra) ++ Lcnot ++ LcV) ≤ 2 * gateDepth G cV
    omega
  -- Gate count.
  have hLcV_cnt : gateCount G LcV = pairs.length * gateCount G cV := by
    have hflat : ∀ (Ls : List (Circuit N)),
        gateCount G Ls.flatten = (Ls.map (gateCount G)).sum := by
      intro Ls; induction Ls with
      | nil => simp
      | cons C Ls ih => rw [List.flatten_cons, gateCount_append, ih, List.map_cons, List.sum_cons]
    rw [hflat, List.map_map]
    have hconst : ∀ x ∈ pairs.attach,
        (gateCount G ∘ fun ⟨p, hp⟩ ↦ cV.mapWires (consEmb p.1 p.2 (hvalid p hp).2.2)) x =
          gateCount G cV := fun ⟨p, hp⟩ _ ↦ gateCount_mapWires G _ cV
    rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_attach]
  have hW_cnt : gateCount G W = (2 * pairs.length + extra.toList.length) * gateCount G cV := by
    have hc0 : gateCount G Lcnot = 0 := gateCount_eq_zero_of_disjoint hLcnot_over hdisjG
    have hex_cnt : gateCount G Lextra = extra.toList.length * gateCount G cV := by
      cases hex : extra with
      | none => rw [hLextra_none hex]; simp
      | some t₀ => rw [hLextra_some hex, gateCount_mapWires]; simp
    simp only [W, gateCount_append, hc0, hLcV_cnt, hex_cnt]
    ring
  -- Wire-support property.
  have hW_wires : ∀ g ∈ W, ∀ i, g.wires i = c ∨
      (∃ p ∈ pairs, g.wires i = p.1 ∨ ∃ j, p.2 j = g.wires i) ∨
      (∃ t₀ ∈ extra, ∃ j, t₀ j = g.wires i) := by
    intro g hg i
    have hLcnot_w : ∀ g' ∈ Lcnot, ∀ i', g'.wires i' = c ∨
        ∃ p ∈ pairs, g'.wires i' = p.1 ∨ ∃ j, p.2 j = g'.wires i' := by
      intro g' hg' i'
      obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hg'
      fin_cases i'
      · exact Or.inl rfl
      · exact Or.inr ⟨p, hp, Or.inl rfl⟩
    have hLcV_w : ∀ g' ∈ LcV, ∀ i', ∃ p ∈ pairs, g'.wires i' = p.1 ∨ ∃ j, p.2 j = g'.wires i' := by
      intro g' hg' i'
      obtain ⟨C, hC, hg'C⟩ := List.mem_flatten.mp hg'
      obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hC
      obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg'C
      refine ⟨p, hp, ?_⟩
      simp only [PlacedGate.mapWires]
      change consEmb p.1 p.2 (hvalid p hp).2.2 (g₀.wires i') = p.1 ∨
        ∃ j, p.2 j = consEmb p.1 p.2 (hvalid p hp).2.2 (g₀.wires i')
      generalize g₀.wires i' = w
      refine Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) w
    have hLex_w : ∀ g' ∈ Lextra, ∀ i', g'.wires i' = c ∨ ∃ t₀ ∈ extra, ∃ j, t₀ j = g'.wires i' := by
      intro g' hg' i'
      cases hex : extra with
      | none => rw [hLextra_none hex] at hg'; simp at hg'
      | some t₀ =>
        rw [hLextra_some hex] at hg'
        obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg'
        simp only [PlacedGate.mapWires]
        change consEmb c t₀ (hextra t₀ (by simp [hex])).1 (g₀.wires i') = c ∨
          ∃ t₁ ∈ some t₀, ∃ j, t₁ j = consEmb c t₀ (hextra t₀ (by simp [hex])).1 (g₀.wires i')
        generalize g₀.wires i' = w
        refine Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨t₀, by simp, j, rfl⟩) w
    simp only [W, List.mem_append] at hg
    rcases hg with (((h | (h | h)) | h) | h)
    · exact (hLcnot_w g h i).imp id Or.inl
    · exact Or.inr (Or.inl (hLcV_w g h i))
    · exact (hLex_w g h i).imp id Or.inr
    · exact (hLcnot_w g h i).imp id Or.inl
    · exact Or.inr (Or.inl (hLcV_w g h i))
  -- Exact matrix identity!
  -- First, prove the base matrix identity for `Lcnot ++ LcV ++ Lcnot ++ LcV` by induction on
  -- `pairs`.
  have hbase_mat : ∀ (ps : List (Fin N × (Fin r ↪ Fin N)))
      (hv : ∀ p ∈ ps, c ≠ p.1 ∧ (∀ i, p.2 i ≠ c) ∧ (∀ i, p.2 i ≠ p.1))
      (hp : ps.Pairwise fun p q ↦
        p.1 ≠ q.1 ∧ (∀ i, p.2 i ≠ q.1) ∧ (∀ i, q.2 i ≠ p.1) ∧ (∀ i j, p.2 i ≠ q.2 j)),
      let cn : Circuit N := ps.attach.map fun ⟨p, h⟩ ↦ placedCNOT c p.1 (hv p h).1
      let cv : Circuit N :=
        (ps.attach.map fun ⟨p, h⟩ ↦ cV.mapWires (consEmb p.1 p.2 (hv p h).2.2)).flatten
      Circuit.matrix cv * Circuit.matrix cn * Circuit.matrix cv * Circuit.matrix cn =
        (ps.attach.map fun ⟨p, h⟩ ↦
          place (consEmb c p.2 (hv p h).2.1) (controlledUnitary V)).prod := by
    intro ps
    induction ps with
    | nil => intro _ _; simp
    | cons p ps ih =>
      intro hv hp
      obtain ⟨hcb, htc, htb⟩ := hv p List.mem_cons_self
      obtain ⟨hp_ps, hps⟩ := List.pairwise_cons.mp hp
      have hv_ps : ∀ q ∈ ps, c ≠ q.1 ∧ (∀ i, q.2 i ≠ c) ∧ (∀ i, q.2 i ≠ q.1) :=
        fun q hq ↦ hv q (List.mem_cons_of_mem _ hq)
      let cn1 : unitaryGroup (Fin N → Bool) ℂ := (placedCNOT c p.1 hcb).matrix
      let cv1 : unitaryGroup (Fin N → Bool) ℂ :=
        place (consEmb p.1 p.2 htb) (controlledUnitary V)
      let cnRest : Circuit N := ps.attach.map fun ⟨q, hq⟩ ↦ placedCNOT c q.1 (hv_ps q hq).1
      let cvRest : Circuit N :=
        (ps.attach.map fun ⟨q, hq⟩ ↦ cV.mapWires (consEmb q.1 q.2 (hv_ps q hq).2.2)).flatten
      have hcn_split : Circuit.matrix ((p :: ps).attach.map fun ⟨q, hq⟩ ↦
            placedCNOT c q.1 (hv q hq).1) =
          Circuit.matrix cnRest * cn1 := by
        simp only [List.attach_cons, List.map_cons, List.map_map, Circuit.matrix_cons]
        rfl
      have hcv_split : Circuit.matrix (((p :: ps).attach.map fun ⟨q, hq⟩ ↦
            cV.mapWires (consEmb q.1 q.2 (hv q hq).2.2)).flatten) =
          Circuit.matrix cvRest * cv1 := by
        simp only [List.attach_cons, List.map_cons, List.map_map, List.flatten_cons,
          Circuit.matrix_append, circuit_matrix_mapWires_eq_place, hcV_mat]
        rfl
      -- Commutation between `(cn1, cv1)` and `(cnRest, cvRest)`.
      have h_cn1_cnRest : cn1 * Circuit.matrix cnRest = Circuit.matrix cnRest * cn1 := by
        have haux : ∀ (l : List (Fin N × (Fin r ↪ Fin N)))
            (hl : ∀ q ∈ l, c ≠ q.1 ∧ p.1 ≠ q.1),
            cn1 * Circuit.matrix (l.attach.map fun x ↦ placedCNOT c x.1.1 (hl x.1 x.2).1) =
            Circuit.matrix (l.attach.map fun x ↦ placedCNOT c x.1.1 (hl x.1 x.2).1) * cn1 := by
          intro l; induction l with
          | nil => intro _; simp
          | cons q l ihl =>
            intro hl
            simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
              Circuit.matrix_cons]
            rw [← mul_assoc, ihl (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)), mul_assoc,
              placedCNOT_commute_same_ctrl c p.1 q.1 hcb (hl q List.mem_cons_self).1
                (hl q List.mem_cons_self).2, ← mul_assoc]
        exact haux ps (fun q hq ↦ ⟨(hv_ps q hq).1, (hp_ps q hq).1⟩)
      have h_cn1_cvRest : cn1 * Circuit.matrix cvRest = Circuit.matrix cvRest * cn1 := by
        have haux : ∀ (l : List (Fin N × (Fin r ↪ Fin N)))
            (hl : ∀ q ∈ l, (∀ i, q.2 i ≠ q.1) ∧ (∀ i, q.2 i ≠ c) ∧
              p.1 ≠ q.1 ∧ (∀ i, q.2 i ≠ p.1)),
            cn1 * Circuit.matrix ((l.attach.map fun x ↦
              cV.mapWires (consEmb x.1.1 x.1.2 (hl x.1 x.2).1)).flatten) =
            Circuit.matrix ((l.attach.map fun x ↦
              cV.mapWires (consEmb x.1.1 x.1.2 (hl x.1 x.2).1)).flatten) * cn1 := by
          intro l; induction l with
          | nil => intro _; simp
          | cons q l ihl =>
            intro hl
            obtain ⟨hq1, hqc, hpq, hqp⟩ := hl q List.mem_cons_self
            simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
              List.flatten_cons, Circuit.matrix_append, circuit_matrix_mapWires_eq_place, hcV_mat]
            rw [← mul_assoc, ihl (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)), mul_assoc,
              cnot_commute_controlled V c p.1 q.1 hcb q.2 hq1 hqp hqc hpq, ← mul_assoc]
        exact haux ps (fun q hq ↦ ⟨(hv_ps q hq).2.2, (hv_ps q hq).2.1,
          (hp_ps q hq).1, (hp_ps q hq).2.2.1⟩)
      have h_cv1_cnRest : cv1 * Circuit.matrix cnRest = Circuit.matrix cnRest * cv1 := by
        have haux : ∀ (l : List (Fin N × (Fin r ↪ Fin N)))
            (hl : ∀ q ∈ l, c ≠ q.1 ∧ p.1 ≠ q.1 ∧ (∀ i, p.2 i ≠ q.1)),
            cv1 * Circuit.matrix (l.attach.map fun x ↦ placedCNOT c x.1.1 (hl x.1 x.2).1) =
            Circuit.matrix (l.attach.map fun x ↦ placedCNOT c x.1.1 (hl x.1 x.2).1) * cv1 := by
          intro l; induction l with
          | nil => intro _; simp
          | cons q l ihl =>
            intro hl
            obtain ⟨hcq, hpq, hptq⟩ := hl q List.mem_cons_self
            simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
              Circuit.matrix_cons]
            rw [← mul_assoc, ihl (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)), mul_assoc,
              ← cnot_commute_controlled V c q.1 p.1 hcq p.2 htb hptq htc hpq.symm, ← mul_assoc]
        exact haux ps (fun q hq ↦ ⟨(hv_ps q hq).1, (hp_ps q hq).1, (hp_ps q hq).2.1⟩)
      have h_cv1_cvRest : cv1 * Circuit.matrix cvRest = Circuit.matrix cvRest * cv1 := by
        have haux : ∀ (l : List (Fin N × (Fin r ↪ Fin N)))
            (hl : ∀ q ∈ l, (∀ i, q.2 i ≠ q.1) ∧ (∀ i, p.2 i ≠ q.1) ∧
              (∀ i, q.2 i ≠ p.1) ∧ (∀ i j, p.2 i ≠ q.2 j)),
            cv1 * Circuit.matrix ((l.attach.map fun x ↦
              cV.mapWires (consEmb x.1.1 x.1.2 (hl x.1 x.2).1)).flatten) =
            Circuit.matrix ((l.attach.map fun x ↦
              cV.mapWires (consEmb x.1.1 x.1.2 (hl x.1 x.2).1)).flatten) * cv1 := by
          intro l; induction l with
          | nil => intro _; simp
          | cons q l ihl =>
            intro hl
            obtain ⟨hq1, hptq, hqtp, hdisj⟩ := hl q List.mem_cons_self
            simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
              List.flatten_cons, Circuit.matrix_append, circuit_matrix_mapWires_eq_place, hcV_mat]
            rw [← mul_assoc, ihl (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)), mul_assoc,
              controlled_commute_of_disjoint_targets V V p.1 q.1 p.2 q.2 htb hq1 hdisj hqtp hptq,
              ← mul_assoc]
        exact haux ps (fun q hq ↦ ⟨(hv_ps q hq).2.2, (hp_ps q hq).2.1,
          (hp_ps q hq).2.2.1, (hp_ps q hq).2.2.2⟩)
      have hprod_comm :
          place (consEmb c p.2 htc) (controlledUnitary V) *
            (ps.attach.map fun ⟨q, hq⟩ ↦
              place (consEmb c q.2 (hv_ps q hq).2.1) (controlledUnitary V)).prod =
          (ps.attach.map fun ⟨q, hq⟩ ↦
            place (consEmb c q.2 (hv_ps q hq).2.1) (controlledUnitary V)).prod *
            place (consEmb c p.2 htc) (controlledUnitary V) := by
        have haux : ∀ (l : List (Fin N × (Fin r ↪ Fin N)))
            (hl : ∀ q ∈ l, (∀ i, q.2 i ≠ c) ∧ (∀ i j, p.2 i ≠ q.2 j)),
            place (consEmb c p.2 htc) (controlledUnitary V) *
              (l.attach.map fun x ↦
                place (consEmb c x.1.2 (hl x.1 x.2).1) (controlledUnitary V)).prod =
            (l.attach.map fun x ↦
              place (consEmb c x.1.2 (hl x.1 x.2).1) (controlledUnitary V)).prod *
              place (consEmb c p.2 htc) (controlledUnitary V) := by
          intro l; induction l with
          | nil => intro _; simp
          | cons q l ihl =>
            intro hl
            obtain ⟨hqc, hdisj⟩ := hl q List.mem_cons_self
            simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
              List.prod_cons]
            rw [← mul_assoc,
              controlled_commute_of_disjoint_targets V V c c p.2 q.2 htc hqc hdisj hqc htc,
              mul_assoc, ihl (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)), ← mul_assoc]
        exact haux ps (fun q hq ↦ ⟨(hv_ps q hq).2.1, (hp_ps q hq).2.2.2⟩)
      dsimp only
      rw [hcn_split, hcv_split]
      have hrearr :
          (Circuit.matrix cvRest * cv1) * (Circuit.matrix cnRest * cn1) *
            (Circuit.matrix cvRest * cv1) * (Circuit.matrix cnRest * cn1) =
          (Circuit.matrix cvRest * Circuit.matrix cnRest * Circuit.matrix cvRest *
            Circuit.matrix cnRest) * (cv1 * cn1 * cv1 * cn1) := by
        calc (Circuit.matrix cvRest * cv1) * (Circuit.matrix cnRest * cn1) *
              (Circuit.matrix cvRest * cv1) * (Circuit.matrix cnRest * cn1)
            = Circuit.matrix cvRest * (cv1 * Circuit.matrix cnRest) * cn1 *
              Circuit.matrix cvRest * cv1 * Circuit.matrix cnRest * cn1 := by simp only [mul_assoc]
          _ = Circuit.matrix cvRest * (Circuit.matrix cnRest * cv1) * cn1 *
              Circuit.matrix cvRest * cv1 * Circuit.matrix cnRest * cn1 := by rw [h_cv1_cnRest]
          _ = Circuit.matrix cvRest * Circuit.matrix cnRest * cv1 *
              (cn1 * Circuit.matrix cvRest) * cv1 * Circuit.matrix cnRest * cn1 := by
                simp only [mul_assoc]
          _ = Circuit.matrix cvRest * Circuit.matrix cnRest * cv1 *
              (Circuit.matrix cvRest * cn1) * cv1 * Circuit.matrix cnRest * cn1 := by
                rw [h_cn1_cvRest]
          _ = Circuit.matrix cvRest * Circuit.matrix cnRest *
              (cv1 * Circuit.matrix cvRest) * cn1 * cv1 * Circuit.matrix cnRest * cn1 := by
                simp only [mul_assoc]
          _ = Circuit.matrix cvRest * Circuit.matrix cnRest *
              (Circuit.matrix cvRest * cv1) * cn1 * cv1 * Circuit.matrix cnRest * cn1 := by
                rw [h_cv1_cvRest]
          _ = Circuit.matrix cvRest * Circuit.matrix cnRest * Circuit.matrix cvRest *
              cv1 * cn1 * (cv1 * Circuit.matrix cnRest) * cn1 := by simp only [mul_assoc]
          _ = Circuit.matrix cvRest * Circuit.matrix cnRest * Circuit.matrix cvRest *
              cv1 * cn1 * (Circuit.matrix cnRest * cv1) * cn1 := by rw [h_cv1_cnRest]
          _ = Circuit.matrix cvRest * Circuit.matrix cnRest * Circuit.matrix cvRest *
              cv1 * (cn1 * Circuit.matrix cnRest) * cv1 * cn1 := by simp only [mul_assoc]
          _ = Circuit.matrix cvRest * Circuit.matrix cnRest * Circuit.matrix cvRest *
              cv1 * (Circuit.matrix cnRest * cn1) * cv1 * cn1 := by rw [h_cn1_cnRest]
          _ = Circuit.matrix cvRest * Circuit.matrix cnRest * Circuit.matrix cvRest *
              (cv1 * Circuit.matrix cnRest) * cn1 * cv1 * cn1 := by simp only [mul_assoc]
          _ = Circuit.matrix cvRest * Circuit.matrix cnRest * Circuit.matrix cvRest *
              (Circuit.matrix cnRest * cv1) * cn1 * cv1 * cn1 := by rw [h_cv1_cnRest]
          _ = (Circuit.matrix cvRest * Circuit.matrix cnRest * Circuit.matrix cvRest *
              Circuit.matrix cnRest) * (cv1 * cn1 * cv1 * cn1) := by simp only [mul_assoc]
      rw [hrearr, ih hv_ps hps, toggle_detection_single V hV c p.1 hcb p.2 htc htb, ← hprod_comm]
      simp only [List.attach_cons, List.map_cons, List.map_map, List.prod_cons]
      rfl
  -- Now handle `Lextra` commutation with `Lcnot` and `LcV`.
  have hW_mat : Circuit.matrix W =
      (pairs.attach.map fun x ↦
        place (consEmb c x.1.2 (hvalid x.1 x.2).2.1) (controlledUnitary V)).prod *
      (if h : extra.isSome then
        place (consEmb c (extra.get h) (hextra _ (Option.get_mem h)).1) (controlledUnitary V)
      else 1) := by
    by_cases hex : extra.isSome
    · simp only [dite_eq_left hex]
      let t₀ : Fin r ↪ Fin N := extra.get hex
      obtain ⟨ht₀c, ht₀p⟩ := hextra t₀ (Option.get_mem hex)
      let Uex : unitaryGroup (Fin N → Bool) ℂ :=
        place (consEmb c t₀ ht₀c) (controlledUnitary V)
      have hLex_mat : Circuit.matrix Lextra = Uex := by
        have hLex_eq : Lextra = cV.mapWires (consEmb c t₀ ht₀c) := by
          simp only [Lextra, dite_eq_left hex]; rfl
        rw [hLex_eq, circuit_matrix_mapWires_eq_place, hcV_mat]
      have hUex_cn : Uex * Circuit.matrix Lcnot = Circuit.matrix Lcnot * Uex := by
        have haux : ∀ (l : List (Fin N × (Fin r ↪ Fin N)))
            (hl : ∀ q ∈ l, c ≠ q.1 ∧ ∀ i, t₀ i ≠ q.1),
            Uex * Circuit.matrix (l.attach.map fun x ↦ placedCNOT c x.1.1 (hl x.1 x.2).1) =
            Circuit.matrix (l.attach.map fun x ↦ placedCNOT c x.1.1 (hl x.1 x.2).1) * Uex := by
          intro l; induction l with
          | nil => intro _; simp
          | cons q l ihl =>
            intro hl
            obtain ⟨hcq, ht₀q⟩ := hl q List.mem_cons_self
            simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
              Circuit.matrix_cons]
            rw [← mul_assoc, ihl (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)), mul_assoc,
              ← cnot_commute_controlled V c q.1 c hcq t₀ ht₀c ht₀q ht₀c hcq.symm, ← mul_assoc]
        exact haux pairs (fun q hq ↦ ⟨(hvalid q hq).1, (ht₀p q hq).1⟩)
      have hUex_cv : Uex * Circuit.matrix LcV = Circuit.matrix LcV * Uex := by
        have haux : ∀ (l : List (Fin N × (Fin r ↪ Fin N)))
            (hl : ∀ q ∈ l, (∀ i, q.2 i ≠ q.1) ∧ (∀ i, q.2 i ≠ c) ∧
              (∀ i, t₀ i ≠ q.1) ∧ (∀ i j, t₀ i ≠ q.2 j)),
            Uex * Circuit.matrix ((l.attach.map fun x ↦
              cV.mapWires (consEmb x.1.1 x.1.2 (hl x.1 x.2).1)).flatten) =
            Circuit.matrix ((l.attach.map fun x ↦
              cV.mapWires (consEmb x.1.1 x.1.2 (hl x.1 x.2).1)).flatten) * Uex := by
          intro l; induction l with
          | nil => intro _; simp
          | cons q l ihl =>
            intro hl
            obtain ⟨hq1, hqc, ht₀q, hdisj⟩ := hl q List.mem_cons_self
            simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
              List.flatten_cons, Circuit.matrix_append, circuit_matrix_mapWires_eq_place, hcV_mat]
            rw [← mul_assoc, ihl (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)), mul_assoc,
              controlled_commute_of_disjoint_targets V V c q.1 t₀ q.2 ht₀c hq1 hdisj hqc ht₀q,
              ← mul_assoc]
        exact haux pairs (fun q hq ↦ ⟨(hvalid q hq).2.2, (hvalid q hq).2.1,
          (ht₀p q hq).1, (ht₀p q hq).2⟩)
      simp only [W, Circuit.matrix_append, hLex_mat]
      calc Circuit.matrix LcV *
            (Circuit.matrix Lcnot * (Uex * Circuit.matrix LcV * Circuit.matrix Lcnot))
          = Circuit.matrix LcV * Circuit.matrix Lcnot * Uex * Circuit.matrix LcV *
              Circuit.matrix Lcnot := by simp only [mul_assoc]
        _ = Circuit.matrix LcV * Circuit.matrix Lcnot * (Uex * Circuit.matrix LcV) *
              Circuit.matrix Lcnot := by simp only [mul_assoc]
        _ = Circuit.matrix LcV * Circuit.matrix Lcnot * (Circuit.matrix LcV * Uex) *
              Circuit.matrix Lcnot := by rw [hUex_cv]
        _ = Circuit.matrix LcV * Circuit.matrix Lcnot * Circuit.matrix LcV *
              (Uex * Circuit.matrix Lcnot) := by simp only [mul_assoc]
        _ = Circuit.matrix LcV * Circuit.matrix Lcnot * Circuit.matrix LcV *
              (Circuit.matrix Lcnot * Uex) := by rw [hUex_cn]
        _ = (Circuit.matrix LcV * Circuit.matrix Lcnot * Circuit.matrix LcV *
              Circuit.matrix Lcnot) * Uex := by simp only [mul_assoc]
        _ = _ := by rw [hbase_mat pairs hvalid hpw]
    · simp only [dite_eq_right hex, mul_one]
      have hLex_eq : Lextra = [] := by simp only [Lextra, dite_eq_right hex]
      have hW_eq : W = Lcnot ++ LcV ++ Lcnot ++ LcV := by
        simp only [W, hLex_eq, List.append_nil]
      rw [hW_eq, Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_append]
      simpa [mul_assoc] using hbase_mat pairs hvalid hpw
  exact ⟨W, hW_over, hW_mat, hW_depth, hW_cnt, hW_wires⟩

/-- General list-based ancilla-free toggle detection (**Lemma 3**, ancilla-free half):
given `r ≥ 1`, Hermitian unitary `V : Gate r` (`V * V = 1`), gadget `cV` for `c(V)`, and any
pairwise-disjoint list `ts` of `r`-qubit targets disjoint from control `c`, implements
`∏_{t ∈ ts} c_c(V)_t` in `G`-depth `≤ 4 * gateDepth G cV` and `G`-count
`≤ 2 * ts.length * gateCount G cV`, touching only `{c} ∪ ⋃_{t ∈ ts} range t`. -/
theorem toggle_hermitian_list_no_ancilla {r N : ℕ} (hr : 1 ≤ r) (V : Gate r) (hV : V * V = 1)
    {B G : Set (Σ k, Gate k)} (hcnot : cnotGateSet ⊆ B) (hdisjG : Disjoint cnotGateSet G)
    (cV : Circuit (r + 1)) (hcV_over : Circuit.IsOver B cV)
    (hcV_mat : Circuit.matrix cV = controlledUnitary V)
    (c : Fin N) (ts : List (Fin r ↪ Fin N))
    (hc : ∀ t ∈ ts, ∀ i, t i ≠ c)
    (hpw : ts.Pairwise fun t₁ t₂ ↦ ∀ i j, t₁ i ≠ t₂ j) :
    ∃ W : Circuit N,
      Circuit.IsOver B W ∧
      Circuit.matrix W =
        (ts.attach.map fun ⟨t, ht⟩ ↦
          place (consEmb c t (hc t ht)) (controlledUnitary V)).prod ∧
      gateDepth G W ≤ 4 * gateDepth G cV ∧
      gateCount G W ≤ 2 * ts.length * gateCount G cV ∧
      (∀ g ∈ W, ∀ i, g.wires i = c ∨ ∃ t ∈ ts, ∃ j, t j = g.wires i) := by
  let i0 : Fin r := ⟨0, hr⟩
  let q : ℕ := ts.length / 2
  let ts1 : List (Fin r ↪ Fin N) := ts.take q
  let ts2 : List (Fin r ↪ Fin N) := (ts.drop q).take q
  let rem : List (Fin r ↪ Fin N) := ts.drop (2 * q)
  have hts1_len : ts1.length = q := by simp [ts1, q]; omega
  have hts2_len : ts2.length = q := by simp [ts2, q]; omega
  have hrem_len : rem.length = ts.length % 2 := by simp [rem, q]; omega
  have hts_eq : ts = ts1 ++ ts2 ++ rem := by
    dsimp only [ts1, ts2, rem]
    have h1 : ts = ts.take q ++ ts.drop q := (List.take_append_drop q ts).symm
    have h2 : ts.drop q = (ts.drop q).take q ++ (ts.drop q).drop q :=
      (List.take_append_drop q (ts.drop q)).symm
    have h3 : (ts.drop q).drop q = ts.drop (2 * q) := by
      rw [List.drop_drop]; congr 1; omega
    rw [List.append_assoc, ← h3, ← h2, ← h1]
  -- Pairwise disjointness across the 3 chunks `ts1`, `ts2`, `rem`.
  have hpw_split : (ts1 ++ ts2 ++ rem).Pairwise fun t₁ t₂ ↦ ∀ i j, t₁ i ≠ t₂ j :=
    hts_eq ▸ hpw
  rw [List.pairwise_append] at hpw_split
  obtain ⟨hpw12, hpw_rem, hdisj_12_rem⟩ := hpw_split
  rw [List.pairwise_append] at hpw12
  obtain ⟨hpw1, hpw2, hdisj_1_2⟩ := hpw12
  -- Build zipped pairs for half 1 (`ts1` borrowing `ts2.map (· i0)`) and half 2 (`ts2` borrowing
  -- `ts1.map (· i0)`).
  let pairs1 : List (Fin N × (Fin r ↪ Fin N)) := (ts2.map (· i0)).zip ts1
  let pairs2 : List (Fin N × (Fin r ↪ Fin N)) := (ts1.map (· i0)).zip ts2
  have hp1_len : pairs1.length = q := by simp [pairs1, hts1_len, hts2_len]
  have hp2_len : pairs2.length = q := by simp [pairs2, hts1_len, hts2_len]
  have hp1_snd : pairs1.map Prod.snd = ts1 := by
    rw [List.map_snd_zip]; simp [hts1_len, hts2_len]
  have hp2_snd : pairs2.map Prod.snd = ts2 := by
    rw [List.map_snd_zip]; simp [hts1_len, hts2_len]
  have hmem_ts1 (t : Fin r ↪ Fin N) (ht : t ∈ ts1) : t ∈ ts := by
    rw [hts_eq]; simp [ht]
  have hmem_ts2 (t : Fin r ↪ Fin N) (ht : t ∈ ts2) : t ∈ ts := by
    rw [hts_eq]; simp [ht]
  have hmem_rem (t : Fin r ↪ Fin N) (ht : t ∈ rem) : t ∈ ts := by
    rw [hts_eq]; simp [ht]
  -- Valid & pairwise hypotheses for `pairs1` with `extra := rem.head?`.
  have hval1 : ∀ p ∈ pairs1, c ≠ p.1 ∧ (∀ i, p.2 i ≠ c) ∧ (∀ i, p.2 i ≠ p.1) := by
    rintro ⟨b, t⟩ hp
    obtain ⟨hb, ht⟩ := List.of_mem_zip hp
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hb
    exact ⟨(hc t₂ (hmem_ts2 t₂ ht₂) i0).symm, hc t (hmem_ts1 t ht),
      fun i ↦ hdisj_1_2 t ht t₂ ht₂ i i0⟩
  have hpw_p1 : pairs1.Pairwise fun p q' ↦
      p.1 ≠ q'.1 ∧ (∀ i, p.2 i ≠ q'.1) ∧ (∀ i, q'.2 i ≠ p.1) ∧ (∀ i j, p.2 i ≠ q'.2 j) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have ha1 : a < q := by omega
    have hb1 : b < q := by omega
    simp only [pairs1, List.getElem_zip, List.getElem_map]
    have ht1_disj := (List.pairwise_iff_getElem.mp hpw1) a b (by omega) (by omega) hab
    have ht2_disj := (List.pairwise_iff_getElem.mp hpw2) a b (by omega) (by omega) hab
    have hm1a : ts1[a]'(by omega) ∈ ts1 := List.getElem_mem _
    have hm1b : ts1[b]'(by omega) ∈ ts1 := List.getElem_mem _
    have hm2a : ts2[a]'(by omega) ∈ ts2 := List.getElem_mem _
    have hm2b : ts2[b]'(by omega) ∈ ts2 := List.getElem_mem _
    exact ⟨ht2_disj i0 i0, fun i ↦ hdisj_1_2 _ hm1a _ hm2b i i0,
      fun i ↦ hdisj_1_2 _ hm1b _ hm2a i i0, ht1_disj⟩
  have hextra1 : ∀ t₀ ∈ rem.head?, (∀ i, t₀ i ≠ c) ∧
      ∀ p ∈ pairs1, (∀ i, t₀ i ≠ p.1) ∧ (∀ i j, t₀ i ≠ p.2 j) := by
    intro t₀ ht₀
    have ht₀_rem : t₀ ∈ rem := List.mem_of_head? ht₀
    refine ⟨hc t₀ (hmem_rem t₀ ht₀_rem), ?_⟩
    rintro ⟨b, t⟩ hp
    obtain ⟨hb, ht⟩ := List.of_mem_zip hp
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hb
    exact ⟨fun i h ↦ hdisj_12_rem t₂ (by simp [ht₂]) t₀ ht₀_rem i0 i h.symm,
      fun i j h ↦ hdisj_12_rem t (by simp [ht]) t₀ ht₀_rem j i h.symm⟩
  -- Valid & pairwise hypotheses for `pairs2` with `extra := none`.
  have hval2 : ∀ p ∈ pairs2, c ≠ p.1 ∧ (∀ i, p.2 i ≠ c) ∧ (∀ i, p.2 i ≠ p.1) := by
    rintro ⟨b, t⟩ hp
    obtain ⟨hb, ht⟩ := List.of_mem_zip hp
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hb
    exact ⟨(hc t₁ (hmem_ts1 t₁ ht₁) i0).symm, hc t (hmem_ts2 t ht),
      fun i h ↦ hdisj_1_2 t₁ ht₁ t ht i0 i h.symm⟩
  have hpw_p2 : pairs2.Pairwise fun p q' ↦
      p.1 ≠ q'.1 ∧ (∀ i, p.2 i ≠ q'.1) ∧ (∀ i, q'.2 i ≠ p.1) ∧ (∀ i j, p.2 i ≠ q'.2 j) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have ha1 : a < q := by omega
    have hb1 : b < q := by omega
    simp only [pairs2, List.getElem_zip, List.getElem_map]
    have ht1_disj := (List.pairwise_iff_getElem.mp hpw1) a b (by omega) (by omega) hab
    have ht2_disj := (List.pairwise_iff_getElem.mp hpw2) a b (by omega) (by omega) hab
    have hm1a : ts1[a]'(by omega) ∈ ts1 := List.getElem_mem _
    have hm1b : ts1[b]'(by omega) ∈ ts1 := List.getElem_mem _
    have hm2a : ts2[a]'(by omega) ∈ ts2 := List.getElem_mem _
    have hm2b : ts2[b]'(by omega) ∈ ts2 := List.getElem_mem _
    exact ⟨ht1_disj i0 i0, fun i h ↦ hdisj_1_2 _ hm1b _ hm2a i0 i h.symm,
      fun i h ↦ hdisj_1_2 _ hm1a _ hm2b i0 i h.symm, ht2_disj⟩
  obtain ⟨W1, hW1_over, hW1_mat, hW1_dep, hW1_cnt, hW1_w⟩ :=
    toggle_hermitian_list_borrowed_opt V hV hcnot hdisjG cV hcV_over hcV_mat c pairs1 hval1 hpw_p1
      rem.head? hextra1
  obtain ⟨W2, hW2_over, hW2_mat, hW2_dep, hW2_cnt, hW2_w⟩ :=
    toggle_hermitian_list_borrowed_opt V hV hcnot hdisjG cV hcV_over hcV_mat c pairs2 hval2 hpw_p2
      none (by intro _ h; simp at h)
  -- Since all targets in `ts` share control `c` and are pairwise disjoint, all factors commute,
  -- so `W2 ++ W1` has matrix `Circuit.matrix W1 * Circuit.matrix W2 = prod over ts`.
  refine ⟨W2 ++ W1, isOver_append hW2_over hW1_over, ?_, ?_, ?_, ?_⟩
  · -- Match `Circuit.matrix (W2 ++ W1)` with the product over `ts = ts1 ++ ts2 ++ rem`.
    have hprod_eq : ∀ {l₁ l₂ : List (Fin r ↪ Fin N)} (heq : l₁ = l₂)
        (h₁ : ∀ t ∈ l₁, ∀ i, t i ≠ c) (h₂ : ∀ t ∈ l₂, ∀ i, t i ≠ c),
        (l₁.attach.map fun x ↦ place (consEmb c x.1 (h₁ x.1 x.2)) (controlledUnitary V)).prod =
        (l₂.attach.map fun x ↦ place (consEmb c x.1 (h₂ x.1 x.2)) (controlledUnitary V)).prod := by
      rintro l _ rfl _ _; rfl
    have hprod_snd : ∀ (ps : List (Fin N × (Fin r ↪ Fin N)))
        (hv : ∀ p ∈ ps, ∀ i, p.2 i ≠ c)
        (hsnd : ∀ t ∈ ps.map Prod.snd, ∀ i, t i ≠ c),
        (ps.attach.map fun x ↦ place (consEmb c x.1.2 (hv x.1 x.2)) (controlledUnitary V)).prod =
        ((ps.map Prod.snd).attach.map fun x ↦
          place (consEmb c x.1 (hsnd x.1 x.2)) (controlledUnitary V)).prod := by
      intro ps; induction ps with
      | nil => intro _ _; rfl
      | cons p ps ih =>
        intro hv hsnd
        have hL : ((p :: ps).attach.map fun x ↦
              place (consEmb c x.1.2 (hv x.1 x.2)) (controlledUnitary V)).prod =
            place (consEmb c p.2 (hv p List.mem_cons_self)) (controlledUnitary V) *
              (ps.attach.map fun x ↦ place (consEmb c x.1.2 (hv x.1 (List.mem_cons_of_mem _ x.2)))
                (controlledUnitary V)).prod := by
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
            List.prod_cons]
        have hR : (((p :: ps).map Prod.snd).attach.map fun x ↦
              place (consEmb c x.1 (hsnd x.1 x.2)) (controlledUnitary V)).prod =
            place (consEmb c p.2 (hsnd p.2 List.mem_cons_self)) (controlledUnitary V) *
              ((ps.map Prod.snd).attach.map fun x ↦
                place (consEmb c x.1 (hsnd x.1 (List.mem_cons_of_mem _ x.2)))
                  (controlledUnitary V)).prod := by
          change ((p.2 :: ps.map Prod.snd).attach.map fun x ↦
              place (consEmb c x.1 (hsnd x.1 x.2)) (controlledUnitary V)).prod = _
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
            List.prod_cons]
        rw [hL, hR]
        congr 1
        exact ih (fun q hq ↦ hv q (List.mem_cons_of_mem _ hq))
          (fun t ht ↦ hsnd t (List.mem_cons_of_mem _ ht))
    have h1_eq : (pairs1.attach.map fun x ↦
          place (consEmb c x.1.2 (hval1 x.1 x.2).2.1) (controlledUnitary V)).prod =
        (ts1.attach.map fun x ↦
          place (consEmb c x.1 (hc x.1 (hmem_ts1 x.1 x.2))) (controlledUnitary V)).prod := by
      have h := hprod_snd pairs1 (fun p hp ↦ (hval1 p hp).2.1) (fun t ht ↦ by
        rw [hp1_snd] at ht; exact hc t (hmem_ts1 t ht))
      exact h.trans (hprod_eq hp1_snd (fun t ht ↦ by rw [hp1_snd] at ht; exact hc t (hmem_ts1 t ht))
        (fun t ht ↦ hc t (hmem_ts1 t ht)))
    have h2_eq : (pairs2.attach.map fun x ↦
          place (consEmb c x.1.2 (hval2 x.1 x.2).2.1) (controlledUnitary V)).prod =
        (ts2.attach.map fun x ↦
          place (consEmb c x.1 (hc x.1 (hmem_ts2 x.1 x.2))) (controlledUnitary V)).prod := by
      have h := hprod_snd pairs2 (fun p hp ↦ (hval2 p hp).2.1) (fun t ht ↦ by
        rw [hp2_snd] at ht; exact hc t (hmem_ts2 t ht))
      exact h.trans (hprod_eq hp2_snd (fun t ht ↦ by rw [hp2_snd] at ht; exact hc t (hmem_ts2 t ht))
        (fun t ht ↦ hc t (hmem_ts2 t ht)))
    have hrem_eq :
        (if h : rem.head?.isSome then
          place (consEmb c (rem.head?.get h) (hextra1 _ (Option.get_mem h)).1) (controlledUnitary V)
        else 1) =
        (rem.attach.map fun x ↦
          place (consEmb c x.1 (hc x.1 (hmem_rem x.1 x.2))) (controlledUnitary V)).prod := by
      have hgen : ∀ (r0 : List (Fin r ↪ Fin N)) (hrlen : r0.length ≤ 1)
          (hr : ∀ t ∈ r0, ∀ i, t i ≠ c)
          (hex : ∀ t₀ ∈ r0.head?, ∀ i, t₀ i ≠ c),
          (if h : r0.head?.isSome then
            place (consEmb c (r0.head?.get h) (hex _ (Option.get_mem h))) (controlledUnitary V)
          else 1) =
          (r0.attach.map fun x ↦
            place (consEmb c x.1 (hr x.1 x.2)) (controlledUnitary V)).prod := by
        intro r0
        cases r0 with
        | nil => intro _ _ _; simp
        | cons t₀ rest =>
          intro hrlen _ _
          have hrest : rest = [] := by
            rw [List.length_cons] at hrlen
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hrest; simp
      exact hgen rem (by
          have : ts.length % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
          omega)
        (fun t ht ↦ hc t (hmem_rem t ht)) (fun t₀ ht₀ ↦ (hextra1 t₀ ht₀).1)
    -- Commute `ts2` product past `rem` product so `ts1 * rem * ts2 = ts1 * ts2 * rem`.
    have hcomm_lists : ∀ (l₁ l₂ : List (Fin r ↪ Fin N))
        (h₁ : ∀ t ∈ l₁, ∀ i, t i ≠ c) (h₂ : ∀ t ∈ l₂, ∀ i, t i ≠ c)
        (hd : ∀ t₁ ∈ l₁, ∀ t₂ ∈ l₂, ∀ i j, t₁ i ≠ t₂ j),
        (l₁.attach.map fun x ↦ place (consEmb c x.1 (h₁ x.1 x.2)) (controlledUnitary V)).prod *
        (l₂.attach.map fun x ↦ place (consEmb c x.1 (h₂ x.1 x.2)) (controlledUnitary V)).prod =
        (l₂.attach.map fun x ↦ place (consEmb c x.1 (h₂ x.1 x.2)) (controlledUnitary V)).prod *
        (l₁.attach.map fun x ↦ place (consEmb c x.1 (h₁ x.1 x.2)) (controlledUnitary V)).prod := by
      intro l₁; induction l₁ with
      | nil => intro _ _ _ _; simp
      | cons a l₁ ihl =>
        intro l₂ h₁ h₂ hd
        have hsingle : ∀ (l : List (Fin r ↪ Fin N)) (hl : ∀ t ∈ l, ∀ i, t i ≠ c)
            (hda : ∀ t ∈ l, ∀ i j, a i ≠ t j),
            place (consEmb c a (h₁ a List.mem_cons_self)) (controlledUnitary V) *
              (l.attach.map fun x ↦
                place (consEmb c x.1 (hl x.1 x.2)) (controlledUnitary V)).prod =
            (l.attach.map fun x ↦
              place (consEmb c x.1 (hl x.1 x.2)) (controlledUnitary V)).prod *
              place (consEmb c a (h₁ a List.mem_cons_self)) (controlledUnitary V) := by
          intro l; induction l with
          | nil => intro _ _; simp
          | cons b l ihl' =>
            intro hl hda
            simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
              List.prod_cons]
            rw [← mul_assoc,
              controlled_commute_of_disjoint_targets V V c c a b
                (h₁ a List.mem_cons_self) (hl b List.mem_cons_self)
                (hda b List.mem_cons_self) (hl b List.mem_cons_self) (h₁ a List.mem_cons_self),
              mul_assoc, ihl' (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht))
                (fun t ht ↦ hda t (List.mem_cons_of_mem _ ht)), ← mul_assoc]
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.prod_cons]
        rw [mul_assoc, ihl l₂ (fun t ht ↦ h₁ t (List.mem_cons_of_mem _ ht)) h₂
            (fun t₁ ht₁ t₂ ht₂ ↦ hd t₁ (List.mem_cons_of_mem _ ht₁) t₂ ht₂),
          ← mul_assoc, hsingle l₂ h₂ (fun t₂ ht₂ ↦ hd a List.mem_cons_self t₂ ht₂), mul_assoc]
    have hprod_append : ∀ (l₁ l₂ : List (Fin r ↪ Fin N))
        (h₁₂ : ∀ t ∈ l₁ ++ l₂, ∀ i, t i ≠ c),
        ((l₁ ++ l₂).attach.map fun x ↦
          place (consEmb c x.1 (h₁₂ x.1 x.2)) (controlledUnitary V)).prod =
        (l₁.attach.map fun x ↦
          place (consEmb c x.1 (h₁₂ x.1 (List.mem_append_left _ x.2))) (controlledUnitary V)).prod *
        (l₂.attach.map fun x ↦
          place (consEmb c x.1 (h₁₂ x.1 (List.mem_append_right _ x.2)))
            (controlledUnitary V)).prod := by
      intro l₁ l₂; induction l₁ with
      | nil => intro _; simp
      | cons a l₁ ihl =>
        intro h₁₂
        simp only [List.cons_append, List.attach_cons, List.map_cons, List.map_map,
          Function.comp_def, List.prod_cons, mul_assoc]
        congr 1
        exact ihl (fun t ht ↦ h₁₂ t (List.mem_cons_of_mem _ ht))
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, mul_one] at hW2_mat
    rw [Circuit.matrix_append, hW1_mat, hW2_mat, h1_eq, h2_eq, hrem_eq, mul_assoc,
      hcomm_lists rem ts2 (fun t ht ↦ hc t (hmem_rem t ht)) (fun t ht ↦ hc t (hmem_ts2 t ht))
        (fun t₁ ht₁ t₂ ht₂ i j h ↦ hdisj_12_rem t₂ (by simp [ht₂]) t₁ ht₁ j i h.symm),
      ← mul_assoc]
    have hts_prod : (ts.attach.map fun x ↦
          place (consEmb c x.1 (hc x.1 x.2)) (controlledUnitary V)).prod =
        ((ts1 ++ ts2 ++ rem).attach.map fun x ↦
          place (consEmb c x.1 (hc x.1 (by rw [hts_eq]; exact x.2)))
            (controlledUnitary V)).prod :=
      hprod_eq hts_eq (fun t ht ↦ hc t ht) (fun t ht ↦ hc t (by rw [hts_eq]; exact ht))
    rw [hts_prod,
      hprod_append (ts1 ++ ts2) rem (fun t ht ↦ hc t (by rw [hts_eq]; exact ht)),
      hprod_append ts1 ts2 (fun t ht ↦ hc t (by rw [hts_eq]; exact List.mem_append_left _ ht))]
  · exact le_trans (gateDepth_append_le G W2 W1) (by omega)
  · rw [gateCount_append, hW1_cnt, hW2_cnt, hp1_len, hp2_len]
    have hopt_len : rem.head?.toList.length ≤ rem.length := by
      have h : ∀ l : List (Fin r ↪ Fin N), l.head?.toList.length ≤ l.length := by
        intro l; cases l <;> simp
      exact h rem
    have hsum_le : 2 * q + (2 * q + rem.head?.toList.length) ≤ 2 * ts.length := by omega
    calc (2 * q + (none : Option (Fin r ↪ Fin N)).toList.length) * gateCount G cV +
          (2 * q + rem.head?.toList.length) * gateCount G cV
        = (2 * q + (2 * q + rem.head?.toList.length)) * gateCount G cV := by simp; ring
      _ ≤ (2 * ts.length) * gateCount G cV := Nat.mul_le_mul_right _ hsum_le
  · intro g hg i
    rcases List.mem_append.mp hg with h2 | h1
    · rcases hW2_w g h2 i with hc' | ⟨p, hp, hp'⟩ | ⟨t₀, ht₀, _⟩
      · exact Or.inl hc'
      · obtain ⟨hb, ht⟩ := List.of_mem_zip hp
        obtain ⟨t₁, ht₁, ht₁p⟩ := List.mem_map.mp hb
        rcases hp' with hgp | ⟨j, hj⟩
        · exact Or.inr ⟨t₁, hmem_ts1 t₁ ht₁, i0, ht₁p.trans hgp.symm⟩
        · exact Or.inr ⟨p.2, hmem_ts2 p.2 ht, j, hj⟩
      · simp at ht₀
    · rcases hW1_w g h1 i with hc' | ⟨p, hp, hp'⟩ | ⟨t₀, ht₀, j, hj⟩
      · exact Or.inl hc'
      · obtain ⟨hb, ht⟩ := List.of_mem_zip hp
        obtain ⟨t₂, ht₂, ht₂p⟩ := List.mem_map.mp hb
        rcases hp' with hgp | ⟨j, hj⟩
        · exact Or.inr ⟨t₂, hmem_ts2 t₂ ht₂, i0, ht₂p.trans hgp.symm⟩
        · exact Or.inr ⟨p.2, hmem_ts1 p.2 ht, j, hj⟩
      · exact Or.inr ⟨t₀, hmem_rem t₀ (List.mem_of_head? ht₀), j, hj⟩

/-- Target wire embedding for the `j`-th copy of `V` inside the `(1 + m * r)`-qubit register. -/
@[expose] def copyTargetEmb (r m : ℕ) (j : Fin m) : Fin r ↪ Fin (1 + m * r) :=
  ⟨fun i ↦ ⟨1 + j.1 * r + i.1, by
      have hj : j.1 + 1 ≤ m := j.2
      have hmul : (j.1 + 1) * r ≤ m * r := Nat.mul_le_mul_right r hj
      have hi := i.2
      nlinarith⟩,
   fun i₁ i₂ h ↦ by
     have hval := congrArg Fin.val h; dsimp only at hval; exact Fin.ext (by omega)⟩

@[simp]
theorem copyTargetEmb_val (r m : ℕ) (j : Fin m) (i : Fin r) :
    (copyTargetEmb r m j i).1 = 1 + j.1 * r + i.1 := rfl

/-- Unitary `c(V^{\otimes m})` on `1 + m * r` qubits (control `0`, `m` disjoint targets). -/
noncomputable def controlledTensorPow {r : ℕ} (V : Gate r) (m : ℕ) :
    unitaryGroup (Fin (1 + m * r) → Bool) ℂ :=
  ((List.finRange m).map fun j ↦
    place (consEmb (0 : Fin (1 + m * r)) (copyTargetEmb r m j)
      (fun i h ↦ by
        have := congrArg Fin.val h; rw [copyTargetEmb_val] at this; simp at this))
      (controlledUnitary V)).prod

/-- **Lemma 3 (borrowed-ancilla half, `thm:togglehermitian`)**: For any Hermitian unitary
`V : Gate r` (`V * V = 1`), `c(V^{\otimes m})` can be implemented with `m` borrowed ancillas in
`c(V)`-depth at most `2` and `c(V)`-count exactly `2 * m` (expressed in general with any gadget
circuit `cV` implementing `c(V)`). -/
theorem toggle_hermitian_borrowed {r m : ℕ} (V : Gate r) (hV : V * V = 1)
    {B G : Set (Σ k, Gate k)} (hcnot : cnotGateSet ⊆ B) (hdisjG : Disjoint cnotGateSet G)
    (cV : Circuit (r + 1)) (hcV_over : Circuit.IsOver B cV)
    (hcV_mat : Circuit.matrix cV = controlledUnitary V) :
    ∃ W : Circuit ((1 + m * r) + m),
      Circuit.IsOver B W ∧
      ImplementsWithBorrowedAncillas (Circuit.matrix W) (controlledTensorPow V m) ∧
      gateDepth G W ≤ 2 * gateDepth G cV ∧
      gateCount G W = 2 * m * gateCount G cV := by
  let N := (1 + m * r) + m
  let mEmb : Fin (1 + m * r) ↪ Fin N := mainEmb (1 + m * r) m
  let aEmb : Fin m ↪ Fin N := ancEmb (1 + m * r) m
  let pairs : List (Fin N × (Fin r ↪ Fin N)) :=
    (List.finRange m).map fun j ↦ (aEmb j, (copyTargetEmb r m j).trans mEmb)
  have hcopy_disj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ∀ i₁ i₂ : Fin r,
      copyTargetEmb r m j₁ i₁ ≠ copyTargetEmb r m j₂ i₂ := by
    intro j₁ j₂ hne i₁ i₂ h
    have hval := congrArg Fin.val h
    rw [copyTargetEmb_val, copyTargetEmb_val] at hval
    have h1 := i₁.2; have h2 := i₂.2
    rcases lt_or_gt_of_ne (fun he ↦ hne (Fin.ext he)) with hlt | hgt
    · have : (j₁.1 + 1) * r ≤ j₂.1 * r := Nat.mul_le_mul_right r hlt
      nlinarith
    · have : (j₂.1 + 1) * r ≤ j₁.1 * r := Nat.mul_le_mul_right r hgt
      nlinarith
  have hval : ∀ p ∈ pairs, (0 : Fin N) ≠ p.1 ∧ (∀ i, p.2 i ≠ 0) ∧ (∀ i, p.2 i ≠ p.1) := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    refine ⟨fun h ↦ by
        have h0 := congrArg Fin.val h
        change 0 = (1 + m * r) + j.1 at h0; omega,
      fun i h ↦ by
        have h0 := congrArg Fin.val h
        change (copyTargetEmb r m j i).1 = 0 at h0
        rw [copyTargetEmb_val] at h0; omega,
      fun i h ↦ by
        have h0 := congrArg Fin.val h
        have hlt := (copyTargetEmb r m j i).2
        change (copyTargetEmb r m j i).1 = (1 + m * r) + j.1 at h0; omega⟩
  have hpw : pairs.Pairwise fun p q ↦
      p.1 ≠ q.1 ∧ (∀ i, p.2 i ≠ q.1) ∧ (∀ i, q.2 i ≠ p.1) ∧ (∀ i j, p.2 i ≠ q.2 j) := by
    unfold pairs
    rw [List.pairwise_map]
    refine (List.nodup_finRange m).imp ?_
    intro j₁ j₂ hne
    refine ⟨fun h ↦ hne (aEmb.injective h),
      fun i h ↦ by
        have h0 := congrArg Fin.val h; have hlt := (copyTargetEmb r m j₁ i).2
        change (copyTargetEmb r m j₁ i).1 = (1 + m * r) + j₂.1 at h0; omega,
      fun i h ↦ by
        have h0 := congrArg Fin.val h; have hlt := (copyTargetEmb r m j₂ i).2
        change (copyTargetEmb r m j₂ i).1 = (1 + m * r) + j₁.1 at h0; omega,
      fun i₁ i₂ h ↦ hcopy_disj j₁ j₂ hne i₁ i₂ (mEmb.injective h)⟩
  obtain ⟨W, hW_over, hW_mat, hW_dep, hW_cnt, _⟩ :=
    toggle_hermitian_list_borrowed_opt V hV hcnot hdisjG cV hcV_over hcV_mat 0 pairs hval hpw
      none (by intro _ h; simp at h)
  refine ⟨W, hW_over, ?_, hW_dep, by simpa [pairs] using hW_cnt⟩
  rw [implementsWithBorrowedAncillas_iff]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, mul_one] at hW_mat
  rw [hW_mat, controlledTensorPow, map_list_prod, List.map_map]
  have haux : ∀ (l : List (Fin m))
      (hl : ∀ p ∈ l.map (fun j ↦ (aEmb j, (copyTargetEmb r m j).trans mEmb)),
        ∀ i, p.2 i ≠ (0 : Fin N)),
      ((l.map fun j ↦ (aEmb j, (copyTargetEmb r m j).trans mEmb)).attach.map fun x ↦
        place (consEmb (0 : Fin N) x.1.2 (hl x.1 x.2)) (controlledUnitary V)).prod =
      (l.map fun j ↦ place mEmb (place (consEmb (0 : Fin (1 + m * r)) (copyTargetEmb r m j)
        (fun i h ↦ by have := congrArg Fin.val h; simp at this))
        (controlledUnitary V))).prod := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons j l ihl =>
      intro hl
      have hL : (((j :: l).map fun j ↦ (aEmb j, (copyTargetEmb r m j).trans mEmb)).attach.map
            fun x ↦ place (consEmb (0 : Fin N) x.1.2 (hl x.1 x.2)) (controlledUnitary V)).prod =
          place (consEmb (0 : Fin N) ((copyTargetEmb r m j).trans mEmb) (hl _ List.mem_cons_self))
            (controlledUnitary V) *
          ((l.map fun j ↦ (aEmb j, (copyTargetEmb r m j).trans mEmb)).attach.map
            fun x ↦ place (consEmb (0 : Fin N) x.1.2 (hl x.1 (List.mem_cons_of_mem _ x.2)))
              (controlledUnitary V)).prod := by
        change (((aEmb j, (copyTargetEmb r m j).trans mEmb) ::
            l.map fun j ↦ (aEmb j, (copyTargetEmb r m j).trans mEmb)).attach.map fun x ↦
              place (consEmb (0 : Fin N) x.1.2 (hl x.1 x.2)) (controlledUnitary V)).prod = _
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.prod_cons]
      rw [hL, List.map_cons, List.prod_cons]
      congr 1
      · rw [← place_trans]
        exact congrArg (fun e ↦ place e (controlledUnitary V))
          (by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i)
      · exact ihl (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp))
  exact haux (List.finRange m) (fun p hp ↦ (hval p hp).2.1)

/-- **Lemma 3 (ancilla-free half, `thm:togglehermitian`)**: For any Hermitian unitary `V : Gate r`
(`r ≥ 1`, `V * V = 1`), `c(V^{\otimes m})` can be implemented without ancillas in `c(V)`-depth at
most `4` and `c(V)`-count at most `2 * m`. -/
theorem toggle_hermitian_no_ancilla {r m : ℕ} (hr : 1 ≤ r) (V : Gate r) (hV : V * V = 1)
    {B G : Set (Σ k, Gate k)} (hcnot : cnotGateSet ⊆ B) (hdisjG : Disjoint cnotGateSet G)
    (cV : Circuit (r + 1)) (hcV_over : Circuit.IsOver B cV)
    (hcV_mat : Circuit.matrix cV = controlledUnitary V) :
    ∃ W : Circuit (1 + m * r),
      Circuit.IsOver B W ∧
      Circuit.matrix W = controlledTensorPow V m ∧
      gateDepth G W ≤ 4 * gateDepth G cV ∧
      gateCount G W ≤ 2 * m * gateCount G cV := by
  let ts : List (Fin r ↪ Fin (1 + m * r)) := (List.finRange m).map (copyTargetEmb r m)
  have hc : ∀ t ∈ ts, ∀ i, t i ≠ (0 : Fin (1 + m * r)) := by
    intro t ht i h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    have := congrArg Fin.val h; simp at this
  have hpw : ts.Pairwise fun t₁ t₂ ↦ ∀ i j, t₁ i ≠ t₂ j := by
    unfold ts
    rw [List.pairwise_map]
    refine (List.nodup_finRange m).imp ?_
    intro j₁ j₂ hne i₁ i₂ h
    have hval := congrArg Fin.val h
    rw [copyTargetEmb_val, copyTargetEmb_val] at hval
    have h1 := i₁.2; have h2 := i₂.2
    rcases lt_or_gt_of_ne (fun he ↦ hne (Fin.ext he)) with hlt | hgt
    · have : (j₁.1 + 1) * r ≤ j₂.1 * r := Nat.mul_le_mul_right r hlt
      nlinarith
    · have : (j₂.1 + 1) * r ≤ j₁.1 * r := Nat.mul_le_mul_right r hgt
      nlinarith
  obtain ⟨W, hW_over, hW_mat, hW_dep, hW_cnt, _⟩ :=
    toggle_hermitian_list_no_ancilla hr V hV hcnot hdisjG cV hcV_over hcV_mat 0 ts hc hpw
  refine ⟨W, hW_over, ?_, hW_dep, by simpa [ts] using hW_cnt⟩
  rw [hW_mat, controlledTensorPow]
  have haux : ∀ (l : List (Fin m)) (hl : ∀ t ∈ l.map (copyTargetEmb r m), ∀ i, t i ≠ 0),
      ((l.map (copyTargetEmb r m)).attach.map fun x ↦
        place (consEmb (0 : Fin (1 + m * r)) x.1 (hl x.1 x.2)) (controlledUnitary V)).prod =
      (l.map fun j ↦ place (consEmb (0 : Fin (1 + m * r)) (copyTargetEmb r m j)
        (fun i h ↦ by have := congrArg Fin.val h; simp at this))
        (controlledUnitary V)).prod := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons j l ihl =>
      intro hl
      have hL : (((j :: l).map (copyTargetEmb r m)).attach.map fun x ↦
            place (consEmb (0 : Fin (1 + m * r)) x.1 (hl x.1 x.2)) (controlledUnitary V)).prod =
          place (consEmb (0 : Fin (1 + m * r)) (copyTargetEmb r m j) (hl _ List.mem_cons_self))
            (controlledUnitary V) *
          ((l.map (copyTargetEmb r m)).attach.map fun x ↦
            place (consEmb (0 : Fin (1 + m * r)) x.1 (hl x.1 (List.mem_cons_of_mem _ x.2)))
              (controlledUnitary V)).prod := by
        change ((copyTargetEmb r m j :: l.map (copyTargetEmb r m)).attach.map fun x ↦
            place (consEmb (0 : Fin (1 + m * r)) x.1 (hl x.1 x.2)) (controlledUnitary V)).prod = _
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.prod_cons]
      rw [hL, List.map_cons, List.prod_cons]
      congr 1
      exact ihl (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht))
  exact haux (List.finRange m) hc


end Papers.arxiv_2512_24982
