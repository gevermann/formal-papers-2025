module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Nizhnik, "Deterministic diffusion in
   dynamical systems with a tiled phase space", arXiv:2501.00182,
   https://arxiv.org/abs/2501.00182v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00182.TriangleMeasure

/-!
# Triangle Strip Coordinates and Exact Preimages for `Λ = 4 + 3m`

This module constructs integer strip coordinates `(a₁, a₂, a₃)` on the equilateral triangle tiling,
the bijection `triToA : TriIndex ≃ TriKind × ℤ × ℤ`, and the exact `|4 + 3m|^2`-element finset
`triPreimagesMod3 m idx'` of child triangles whose `triMap (4 + 3m)`-dilated interiors cover
`triInterior idx'` (Section 3, lines 174–177 of `arXiv:2501.00182v1`). All proofs rely
exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `triA1`, `triA2`, `triA3`, `aToTri`, `triToA`: Strip indices `(a₁, a₂, a₃)` and equivalence
  `TriIndex ≃ TriKind × ℤ × ℤ`.
* `triPreimagesMod3`, `card_triPreimagesMod3`, `mem_triPreimagesMod3`: Exact
  `Int.natAbs (4 + 3m) ^ 2`-element preimage finset characterizing
  `triInterior idx' ⊆ triMap (4 + 3 * m) '' triInterior idx`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

private lemma even_two_mul_add_one_iff (n : ℤ) : ¬ Even (2 * n + 1) := by
  intro h; rcases h with ⟨m, hm⟩; omega

/-- First integer strip index `a₁` of tile `idx : TriIndex`. -/
def triA1 (idx : TriIndex) : ℤ :=
  match idx.1 with
  | .up => (triCenterY .up idx.2.1 idx.2.2 - 1) / 3
  | .down => (triCenterY .down idx.2.1 idx.2.2 + 1) / 3 - 1

/-- Second integer strip index `a₂` of tile `idx : TriIndex`. -/
def triA2 (idx : TriIndex) : ℤ :=
  match idx.1 with
  | .up => (triCenterY .up idx.2.1 idx.2.2 - 3 * idx.2.1 + 2 - 3) / 6
  | .down => (triCenterY .down idx.2.1 idx.2.2 - 3 * idx.2.1 - 2 + 3) / 6

/-- Third integer strip index `a₃` of tile `idx : TriIndex`. -/
def triA3 (idx : TriIndex) : ℤ :=
  match idx.1 with
  | .up => (triCenterY .up idx.2.1 idx.2.2 + 3 * idx.2.1 + 2 - 3) / 6
  | .down => (triCenterY .down idx.2.1 idx.2.2 + 3 * idx.2.1 - 2 + 3) / 6

/-- Reconstruct a triangle index `(kind, p, q)` from `(kind, a₂, a₃)`. -/
def aToTri : TriKind × ℤ × ℤ → TriIndex
  | (.up, a₂, a₃) =>
    let p := a₃ - a₂
    let y := 3 * (a₂ + a₃) + 1
    (.up, p, (y - if Even p then 1 else -2) / 6)
  | (.down, a₂, a₃) =>
    let p := a₃ - a₂
    let y := 3 * (a₂ + a₃) - 1
    (.down, p, (y - if Even p then -1 else 2) / 6)

private lemma aToTri_left_inv (idx : TriIndex) : aToTri (idx.1, triA2 idx, triA3 idx) = idx := by
  rcases idx with ⟨k, p, q⟩
  cases k <;> rcases Int.even_or_odd p with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [← two_mul] at *
    have h2 : triA2 (.up, 2 * n, q) = q - n := by simp [triA2, triCenterY_up]; omega
    have h3 : triA3 (.up, 2 * n, q) = q + n := by simp [triA3, triCenterY_up]; omega
    rw [h2, h3]; dsimp [aToTri]
    have hp : (q + n) - (q - n) = 2 * n := by omega
    rw [hp]; simp only [even_two_mul, ↓reduceIte]
    refine Prod.ext rfl (Prod.ext rfl ?_); dsimp only; omega
  · have hodd : ¬ Even (2 * n + 1) := even_two_mul_add_one_iff n
    have h2 : triA2 (.up, 2 * n + 1, q) = q - n - 1 := by
      simp [triA2, triCenterY_up, hodd]; omega
    have h3 : triA3 (.up, 2 * n + 1, q) = q + n := by
      simp [triA3, triCenterY_up, hodd]; omega
    rw [h2, h3]; dsimp [aToTri]
    have hp : (q + n) - (q - n - 1) = 2 * n + 1 := by omega
    rw [hp]; simp only [hodd, ↓reduceIte]
    refine Prod.ext rfl (Prod.ext rfl ?_); dsimp only; omega
  · rw [← two_mul] at *
    have h2 : triA2 (.down, 2 * n, q) = q - n := by simp [triA2, triCenterY_down]; omega
    have h3 : triA3 (.down, 2 * n, q) = q + n := by simp [triA3, triCenterY_down]; omega
    rw [h2, h3]; dsimp [aToTri]
    have hp : (q + n) - (q - n) = 2 * n := by omega
    rw [hp]; simp only [even_two_mul, ↓reduceIte]
    refine Prod.ext rfl (Prod.ext rfl ?_); dsimp only; omega
  · have hodd : ¬ Even (2 * n + 1) := even_two_mul_add_one_iff n
    have h2 : triA2 (.down, 2 * n + 1, q) = q - n := by
      simp [triA2, triCenterY_down, hodd]; omega
    have h3 : triA3 (.down, 2 * n + 1, q) = q + n + 1 := by
      simp [triA3, triCenterY_down, hodd]; omega
    rw [h2, h3]; dsimp [aToTri]
    have hp : (q + n + 1) - (q - n) = 2 * n + 1 := by omega
    rw [hp]; simp only [hodd, ↓reduceIte]
    refine Prod.ext rfl (Prod.ext rfl ?_); dsimp only; omega

private lemma aToTri_right_inv (x : TriKind × ℤ × ℤ) :
    (aToTri x).1 = x.1 ∧ triA2 (aToTri x) = x.2.1 ∧ triA3 (aToTri x) = x.2.2 := by
  rcases x with ⟨k, a₂, a₃⟩
  cases k <;> rcases Int.even_or_odd (a₃ - a₂) with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hp : Even (a₃ - a₂) := ⟨n, hn⟩
    have ha3 : a₃ = a₂ + 2 * n := by omega
    dsimp [aToTri, triA2, triA3]
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [triCenterY_up, hp, ↓reduceIte] <;> omega
  · have hp : ¬ Even (a₃ - a₂) := by intro h; rcases h with ⟨c, hc⟩; omega
    have ha3 : a₃ = a₂ + 2 * n + 1 := by omega
    dsimp [aToTri, triA2, triA3]
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [triCenterY_up, hp, ↓reduceIte] <;> omega
  · have hp : Even (a₃ - a₂) := ⟨n, hn⟩
    have ha3 : a₃ = a₂ + 2 * n := by omega
    dsimp [aToTri, triA2, triA3]
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [triCenterY_down, hp, ↓reduceIte] <;> omega
  · have hp : ¬ Even (a₃ - a₂) := by intro h; rcases h with ⟨c, hc⟩; omega
    have ha3 : a₃ = a₂ + 2 * n + 1 := by omega
    dsimp [aToTri, triA2, triA3]
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [triCenterY_down, hp, ↓reduceIte] <;> omega

/-- Equivalence between `TriIndex` and strip indices `TriKind × ℤ × ℤ` (`(k, a₂, a₃)`). -/
def triToA : TriIndex ≃ TriKind × ℤ × ℤ where
  toFun idx := (idx.1, triA2 idx, triA3 idx)
  invFun := aToTri
  left_inv := aToTri_left_inv
  right_inv x := by
    obtain ⟨h1, h2, h3⟩ := aToTri_right_inv x
    exact Prod.ext h1 (Prod.ext h2 h3)

private noncomputable def triF1' (x : ℝ × ℝ) : ℝ := x.2 / triThirdHeight
private noncomputable def triF2' (x : ℝ × ℝ) : ℝ := x.2 / triThirdHeight - 3 * x.1
private noncomputable def triF3' (x : ℝ × ℝ) : ℝ := x.2 / triThirdHeight + 3 * x.1

private lemma triCenterY_eq_triA (idx : TriIndex) :
    (idx.1 = .up →
      triA1 idx = triA2 idx + triA3 idx ∧
      triCenterY .up idx.2.1 idx.2.2 = 3 * triA1 idx + 1 ∧
      triCenterY .up idx.2.1 idx.2.2 - 3 * idx.2.1 = 6 * triA2 idx + 1 ∧
      triCenterY .up idx.2.1 idx.2.2 + 3 * idx.2.1 = 6 * triA3 idx + 1) ∧
    (idx.1 = .down →
      triA1 idx + 1 = triA2 idx + triA3 idx ∧
      triCenterY .down idx.2.1 idx.2.2 = 3 * triA1 idx + 2 ∧
      triCenterY .down idx.2.1 idx.2.2 - 3 * idx.2.1 = 6 * triA2 idx - 1 ∧
      triCenterY .down idx.2.1 idx.2.2 + 3 * idx.2.1 = 6 * triA3 idx - 1) := by
  rcases idx with ⟨k, p, q⟩
  cases k <;> rcases Int.even_or_odd p with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [← two_mul] at *
    simp only [triA1, triA2, triA3, triCenterY_up, even_two_mul, ↓reduceIte,
      reduceCtorEq, false_implies, true_implies, and_true]
    omega
  · have hodd : ¬ Even (2 * n + 1) := even_two_mul_add_one_iff n
    simp only [triA1, triA2, triA3, triCenterY_up, hodd, ↓reduceIte,
      reduceCtorEq, false_implies, true_implies, and_true]
    omega
  · rw [← two_mul] at *
    simp only [triA1, triA2, triA3, triCenterY_down, even_two_mul, ↓reduceIte,
      reduceCtorEq, false_implies, true_implies, true_and]
    omega
  · have hodd : ¬ Even (2 * n + 1) := even_two_mul_add_one_iff n
    simp only [triA1, triA2, triA3, triCenterY_down, hodd, ↓reduceIte,
      reduceCtorEq, false_implies, true_implies, true_and]
    omega

private lemma triF'_triCenter (idx : TriIndex) :
    triF1' (triCenter idx) = (triCenterY idx.1 idx.2.1 idx.2.2 : ℝ) ∧
    triF2' (triCenter idx) = ((triCenterY idx.1 idx.2.1 idx.2.2 - 3 * idx.2.1 : ℤ) : ℝ) ∧
    triF3' (triCenter idx) = ((triCenterY idx.1 idx.2.1 idx.2.2 + 3 * idx.2.1 : ℤ) : ℝ) := by
  have hne : triThirdHeight ≠ 0 := triThirdHeight_ne_zero
  rcases idx with ⟨k, p, q⟩
  have hf : (triCenter (k, p, q)).1 = (p : ℝ) := by
    cases k <;> simp [triCenter_up, triCenter_down, triCenterUp_fst, triCenterDown_fst]
  have hs := triCenter_snd_eq_triCenterY (k, p, q)
  refine ⟨?_, ?_, ?_⟩
  · dsimp [triF1']; rw [hs, mul_div_cancel_right₀ _ hne]
  · dsimp [triF2']; rw [hs, mul_div_cancel_right₀ _ hne, hf]; push_cast; ring
  · dsimp [triF3']; rw [hs, mul_div_cancel_right₀ _ hne, hf]; push_cast; ring

private lemma mem_triInterior_iff_triF' (idx : TriIndex) (x : ℝ × ℝ) :
    x ∈ triInterior idx ↔
      match idx.1 with
      | .up => triF1' (triCenter idx) - 1 < triF1' x ∧
          triF2' x < triF2' (triCenter idx) + 2 ∧ triF3' x < triF3' (triCenter idx) + 2
      | .down => triF1' x < triF1' (triCenter idx) + 1 ∧
          triF2' (triCenter idx) - 2 < triF2' x ∧ triF3' (triCenter idx) - 2 < triF3' x := by
  have hpos : 0 < triThirdHeight := triThirdHeight_pos
  have hne : triThirdHeight ≠ 0 := triThirdHeight_ne_zero
  rcases idx with ⟨k, p, q⟩
  set c := triCenter (k, p, q)
  have heq1 : x.2 - c.2 = (triF1' x - triF1' c) * triThirdHeight := by
    dsimp [triF1']; field_simp [hne]
  have heq2 : (x.2 - c.2) - 3 * triThirdHeight * (x.1 - c.1) =
      (triF2' x - triF2' c) * triThirdHeight := by
    dsimp [triF2']; field_simp [hne]; ring
  have heq3 : (x.2 - c.2) + 3 * triThirdHeight * (x.1 - c.1) =
      (triF3' x - triF3' c) * triThirdHeight := by
    dsimp [triF3']; field_simp [hne]; ring
  cases k
  · rw [mem_triInterior_up]; dsimp only
    exact ⟨fun ⟨a, b, d⟩ ↦ ⟨by nlinarith, by nlinarith, by nlinarith⟩,
      fun ⟨a, b, d⟩ ↦ ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩
  · rw [mem_triInterior_down]; dsimp only
    exact ⟨fun ⟨a, b, d⟩ ↦ ⟨by nlinarith, by nlinarith, by nlinarith⟩,
      fun ⟨a, b, d⟩ ↦ ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩

private def pairWith (u : ℕ) : ℕ ↪ ℕ × ℕ :=
  ⟨fun v ↦ (u, v), fun _ _ huv ↦ (Prod.ext_iff.mp huv).2⟩

@[simp]
private lemma pairWith_apply (u v : ℕ) : pairWith u v = (u, v) := rfl

private def triPairBound (z : ℤ) : Finset (ℕ × ℕ) :=
  if z < 0 then ∅
  else
    let N := z.toNat
    (Finset.range (N + 1)).biUnion fun u ↦ (Finset.range (N + 1 - u)).map (pairWith u)

private lemma mem_triPairBound {z : ℤ} {u v : ℕ} :
    (u, v) ∈ triPairBound z ↔ (0 ≤ z ∧ (u : ℤ) + (v : ℤ) ≤ z) := by
  dsimp [triPairBound]
  split_ifs with h
  · simp only [Finset.notMem_empty, false_iff, not_and]; intro hz; omega
  · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, pairWith_apply]
    constructor
    · rintro ⟨u', hu', v', hv', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      omega
    · rintro ⟨hz, huv⟩
      exact ⟨u, by omega, v, by omega, rfl⟩

private lemma two_mul_card_triPairBound (N : ℕ) :
    2 * (triPairBound (N : ℤ)).card = (N + 1) * (N + 2) := by
  have hsum : ∀ n : ℕ, 2 * ((Finset.range (n + 1)).sum fun u ↦ n + 1 - u) = (n + 1) * (n + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ']
      have heq : ∑ x ∈ Finset.range (r + 1), (r + 1 + 1 - (x + 1)) =
          ∑ x ∈ Finset.range (r + 1), (r + 1 - x) := by
        refine Finset.sum_congr rfl fun x _ ↦ by omega
      rw [heq]
      simp only [Nat.sub_zero]
      linarith [ih]
  have hcard : (triPairBound (N : ℤ)).card = ∑ u ∈ Finset.range (N + 1), (N + 1 - u) := by
    have hdef : triPairBound (N : ℤ) =
        (Finset.range (N + 1)).biUnion fun u ↦ (Finset.range (N + 1 - u)).map (pairWith u) := by
      dsimp [triPairBound]
      split_ifs with h
      · omega
      · rfl
    rw [hdef, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.card_map, Finset.card_range]
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_map, Finset.mem_range, pairWith_apply] at hp₁ hp₂
      rcases hp₁ with ⟨v₁, _, rfl⟩
      rcases hp₂ with ⟨v₂, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  rw [hcard]; exact hsum N

private lemma triPairEmb_inj (k₀ : TriKind) (c₂ c₃ s₂ s₃ : ℤ)
    (hs₂ : s₂ = 1 ∨ s₂ = -1) (hs₃ : s₃ = 1 ∨ s₃ = -1) :
    Function.Injective fun uv : ℕ × ℕ ↦ aToTri (k₀, c₂ + s₂ * uv.1, c₃ + s₃ * uv.2) := by
  intro p₁ p₂ hp
  have ha2 : c₂ + s₂ * (p₁.1 : ℤ) = c₂ + s₂ * (p₂.1 : ℤ) :=
    (aToTri_right_inv (k₀, c₂ + s₂ * p₁.1, c₃ + s₃ * p₁.2)).2.1.symm.trans
      ((congrArg triA2 hp).trans (aToTri_right_inv (k₀, c₂ + s₂ * p₂.1, c₃ + s₃ * p₂.2)).2.1)
  have ha3 : c₃ + s₃ * (p₁.2 : ℤ) = c₃ + s₃ * (p₂.2 : ℤ) :=
    (aToTri_right_inv (k₀, c₂ + s₂ * p₁.1, c₃ + s₃ * p₁.2)).2.2.symm.trans
      ((congrArg triA3 hp).trans (aToTri_right_inv (k₀, c₂ + s₂ * p₂.1, c₃ + s₃ * p₂.2)).2.2)
  have hu₁ : (p₁.1 : ℤ) = p₂.1 := by
    rcases hs₂ with rfl | rfl <;> omega
  have hu₂ : (p₁.2 : ℤ) = p₂.2 := by
    rcases hs₃ with rfl | rfl <;> omega
  exact Prod.ext (by exact_mod_cast hu₁) (by exact_mod_cast hu₂)

/-- Exact finite set of child triangle indices `idx` whose dilated open image
`triMap (4 + 3m) '' triInterior idx` covers `triInterior idx'`. -/
def triPreimagesMod3 (m : ℤ) (idx' : TriIndex) : Finset TriIndex :=
  let a₂' := triA2 idx'
  let a₃' := triA3 idx'
  if 0 ≤ m + 1 then
    let L := m + 1
    let nU : ℤ := match idx'.1 with | .up => 3 * L | .down => 3 * L - 1
    let nD : ℤ := match idx'.1 with | .up => 3 * L - 1 | .down => 3 * L
    (triPairBound nU).map
      ⟨fun uv ↦ aToTri (.up, a₂' - L + uv.1, a₃' - L + uv.2), by
        have hinj := triPairEmb_inj .up (a₂' - L) (a₃' - L) 1 1 (Or.inl rfl) (Or.inl rfl)
        simpa [one_mul, add_assoc] using hinj⟩ ∪
    (triPairBound nD).map
      ⟨fun uv ↦ aToTri (.down, a₂' + L - uv.1, a₃' + L - uv.2), by
        have hinj := triPairEmb_inj .down (a₂' + L) (a₃' + L) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
        simpa [neg_one_mul, ← sub_eq_add_neg] using hinj⟩
  else
    let K := -(m + 1)
    let nU : ℤ := match idx'.1 with | .up => 3 * K - 3 | .down => 3 * K - 2
    let nD : ℤ := match idx'.1 with | .up => 3 * K - 2 | .down => 3 * K - 3
    (triPairBound nU).map
      ⟨fun uv ↦ aToTri (.up, a₂' + K - 1 - uv.1, a₃' + K - 1 - uv.2), by
        have hinj := triPairEmb_inj .up (a₂' + K - 1) (a₃' + K - 1) (-1) (-1)
          (Or.inr rfl) (Or.inr rfl)
        simpa [neg_one_mul, ← sub_eq_add_neg] using hinj⟩ ∪
    (triPairBound nD).map
      ⟨fun uv ↦ aToTri (.down, a₂' - K + 1 + uv.1, a₃' - K + 1 + uv.2), by
        have hinj := triPairEmb_inj .down (a₂' - K + 1) (a₃' - K + 1) 1 1
          (Or.inl rfl) (Or.inl rfl)
        simpa [one_mul] using hinj⟩

private lemma card_triPairBound_zero : (triPairBound (0 : ℤ)).card = 1 := by
  have h : 2 * (triPairBound (0 : ℤ)).card = 2 := by simpa using two_mul_card_triPairBound 0
  omega

private lemma triPairBound_neg_one : triPairBound (-1 : ℤ) = ∅ := by
  simp [triPairBound]

/-- Exact cardinality `(4 + 3m)^2` of the preimage finset `triPreimagesMod3 m idx'`. -/
theorem card_triPreimagesMod3 (m : ℤ) (idx' : TriIndex) :
    (triPreimagesMod3 m idx').card = Int.natAbs (4 + 3 * m) ^ 2 := by
  have hdisj : ∀ (S₁ S₂ : Finset (ℕ × ℕ)) (f₁ : (ℕ × ℕ) ↪ TriIndex) (f₂ : (ℕ × ℕ) ↪ TriIndex),
      (∀ p, (f₁ p).1 = .up) → (∀ p, (f₂ p).1 = .down) →
      (S₁.map f₁ ∪ S₂.map f₂).card = S₁.card + S₂.card := by
    intro S₁ S₂ f₁ f₂ h1 h2
    rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨p₁, _, rfl⟩
    rcases hx₂ with ⟨p₂, _, heq⟩
    have := congrArg Prod.fst heq
    rw [h1 p₁, h2 p₂] at this
    cases this
  dsimp [triPreimagesMod3]
  split_ifs with hm
  · rw [hdisj _ _ _ _ (fun p ↦ (aToTri_right_inv _).1) (fun p ↦ (aToTri_right_inv _).1)]
    let L : ℕ := (m + 1).toNat
    have hL : (L : ℤ) = m + 1 := Int.toNat_of_nonneg hm
    have habs : Int.natAbs (4 + 3 * m) = 3 * L + 1 := by omega
    rw [habs]
    cases hL0 : L with
    | zero =>
      have hm0 : m + 1 = 0 := by omega
      cases idx'.1 <;>
        simp [hm0, card_triPairBound_zero, triPairBound_neg_one, Finset.card_empty]
    | succ r =>
      have hn1 : 3 * (m + 1) = ((3 * L : ℕ) : ℤ) := by omega
      have hn2 : 3 * (m + 1) - 1 = ((3 * r + 2 : ℕ) : ℤ) := by omega
      have hc1 := two_mul_card_triPairBound (3 * L)
      have hc2 := two_mul_card_triPairBound (3 * r + 2)
      cases idx'.1 <;> dsimp only <;> rw [hn1, hn2] at * <;> nlinarith
  · rw [hdisj _ _ _ _ (fun p ↦ (aToTri_right_inv _).1) (fun p ↦ (aToTri_right_inv _).1)]
    let K : ℕ := (-(m + 1)).toNat
    have hK_pos : 1 ≤ K := by omega
    have hK : (K : ℤ) = -(m + 1) := Int.toNat_of_nonneg (by omega)
    have habs : Int.natAbs (4 + 3 * m) = 3 * K - 1 := by omega
    rw [habs]
    have hn1 : 3 * (-(m + 1)) - 3 = ((3 * K - 3 : ℕ) : ℤ) := by omega
    have hn2 : 3 * (-(m + 1)) - 2 = ((3 * K - 2 : ℕ) : ℤ) := by omega
    have hc1 := two_mul_card_triPairBound (3 * K - 3)
    have hc2 := two_mul_card_triPairBound (3 * K - 2)
    have hr1 : (3 * K - 3) + 1 = 3 * K - 2 := by omega
    have hr2 : (3 * K - 3) + 2 = 3 * K - 1 := by omega
    have hr3 : (3 * K - 2) + 1 = 3 * K - 1 := by omega
    have hr4 : (3 * K - 2) + 2 = 3 * K := by omega
    rw [hr1, hr2] at hc1; rw [hr3, hr4] at hc2
    cases idx'.1 <;> dsimp only <;> rw [hn1, hn2] at * <;> nlinarith

private lemma mod_three_ne_zero' (m : ℤ) : (4 + 3 * (m : ℝ)) ≠ 0 := by
  intro h
  have : (4 + 3 * m : ℤ) = 0 := by exact_mod_cast h
  omega

private lemma triF'_dilate_eq (idx : TriIndex) {Λ : ℝ} (hΛ : Λ ≠ 0) (y : ℝ × ℝ) :
    (triF1' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF1' (triCenter idx)) * Λ =
      triF1' y - triF1' (triCenter idx) ∧
    (triF2' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF2' (triCenter idx)) * Λ =
      triF2' y - triF2' (triCenter idx) ∧
    (triF3' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF3' (triCenter idx)) * Λ =
      triF3' y - triF3' (triCenter idx) := by
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [triF1', triF2', triF3'] <;> rw [dilateFrom_def] <;>
    field_simp [hΛ, triThirdHeight_ne_zero] <;> ring

private lemma mem_dilated_triInterior_iff_triA (m : ℤ) (idx : TriIndex) (y : ℝ × ℝ) :
    y ∈ triMap (4 + 3 * (m : ℝ)) '' triInterior idx ↔
      let a₁ := triA1 idx; let a₂ := triA2 idx; let a₃ := triA3 idx
      match idx.1 with
      | .up =>
        if 0 ≤ m + 1 then
          let L := m + 1
          3 * ((a₁ - L : ℤ) : ℝ) < triF1' y ∧
            triF2' y < 3 * (2 * ((a₂ + L : ℤ) : ℝ) + 1) ∧
            triF3' y < 3 * (2 * ((a₃ + L : ℤ) : ℝ) + 1)
        else
          let K := -(m + 1)
          triF1' y < 3 * ((a₁ + K : ℤ) : ℝ) ∧
            3 * (2 * ((a₂ - K : ℤ) : ℝ) + 1) < triF2' y ∧
            3 * (2 * ((a₃ - K : ℤ) : ℝ) + 1) < triF3' y
      | .down =>
        if 0 ≤ m + 1 then
          let L := m + 1
          triF1' y < 3 * ((a₁ + 1 + L : ℤ) : ℝ) ∧
            3 * (2 * ((a₂ - 1 - L : ℤ) : ℝ) + 1) < triF2' y ∧
            3 * (2 * ((a₃ - 1 - L : ℤ) : ℝ) + 1) < triF3' y
        else
          let K := -(m + 1)
          3 * ((a₁ + 1 - K : ℤ) : ℝ) < triF1' y ∧
            triF2' y < 3 * (2 * ((a₂ - 1 + K : ℤ) : ℝ) + 1) ∧
            triF3' y < 3 * (2 * ((a₃ - 1 + K : ℤ) : ℝ) + 1) := by
  let Λ : ℝ := 4 + 3 * (m : ℝ)
  have hΛ : Λ ≠ 0 := mod_three_ne_zero' m
  have himg : triMap Λ '' triInterior idx = dilateFrom (triCenter idx) Λ '' triInterior idx := by
    ext z; constructor <;> rintro ⟨x, hx, rfl⟩
    · exact ⟨x, hx, (triMap_eq_on_triInterior Λ idx hx).symm⟩
    · exact ⟨x, hx, triMap_eq_on_triInterior Λ idx hx⟩
  rw [himg]
  have hmem_dil : y ∈ dilateFrom (triCenter idx) Λ '' triInterior idx ↔
      dilateFrom (triCenter idx) Λ⁻¹ y ∈ triInterior idx := by
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [dilateFrom_inv_comp _ hΛ x]
    · intro hx; exact ⟨dilateFrom (triCenter idx) Λ⁻¹ y, hx, dilateFrom_comp_inv _ hΛ y⟩
  rw [hmem_dil, mem_triInterior_iff_triF']
  obtain ⟨hf1, hf2, hf3⟩ := triF'_triCenter idx
  obtain ⟨hm1, hm2, hm3⟩ := triF'_dilate_eq idx hΛ y
  have hLpos : 0 ≤ m + 1 → 0 < Λ := fun h ↦ by
    have : (0 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast h
    dsimp [Λ]; linarith
  have hLneg : ¬ (0 ≤ m + 1) → Λ < 0 := fun h ↦ by
    have : (m : ℝ) + 1 ≤ -1 := by exact_mod_cast (by omega : m + 1 ≤ -1)
    dsimp [Λ]; linarith
  cases hk : idx.1
  · obtain ⟨_, hc1, hc2, hc3⟩ := (triCenterY_eq_triA idx).1 hk
    rw [hk] at hf1 hf2 hf3
    have h1 : triF1' (triCenter idx) = 3 * (triA1 idx : ℝ) + 1 := by rw [hf1]; exact_mod_cast hc1
    have h2 : triF2' (triCenter idx) = 6 * (triA2 idx : ℝ) + 1 := by rw [hf2]; exact_mod_cast hc2
    have h3 : triF3' (triCenter idx) = 6 * (triA3 idx : ℝ) + 1 := by rw [hf3]; exact_mod_cast hc3
    split_ifs with hm
    · have hp := hLpos hm
      have c1 : triF1' (triCenter idx) - 1 < triF1' (dilateFrom (triCenter idx) Λ⁻¹ y) ↔
          3 * ((triA1 idx - (m + 1) : ℤ) : ℝ) < triF1' y := by
        have ht : -1 < triF1' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF1' (triCenter idx) ↔
            -1 * Λ < (triF1' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF1' (triCenter idx)) * Λ :=
          ⟨fun h ↦ mul_lt_mul_of_pos_right h hp, fun h ↦ lt_of_mul_lt_mul_right h hp.le⟩
        rw [hm1] at ht; dsimp [Λ] at ht; push_cast
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), h1],
          fun h ↦ by linarith [ht.mpr (by linarith), h1]⟩
      have c2 : triF2' (dilateFrom (triCenter idx) Λ⁻¹ y) < triF2' (triCenter idx) + 2 ↔
          triF2' y < 3 * (2 * ((triA2 idx + (m + 1) : ℤ) : ℝ) + 1) := by
        have ht : triF2' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF2' (triCenter idx) < 2 ↔
            (triF2' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF2' (triCenter idx)) * Λ < 2 * Λ :=
          ⟨fun h ↦ mul_lt_mul_of_pos_right h hp, fun h ↦ lt_of_mul_lt_mul_right h hp.le⟩
        rw [hm2] at ht; dsimp [Λ] at ht; push_cast
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), h2],
          fun h ↦ by linarith [ht.mpr (by linarith), h2]⟩
      have c3 : triF3' (dilateFrom (triCenter idx) Λ⁻¹ y) < triF3' (triCenter idx) + 2 ↔
          triF3' y < 3 * (2 * ((triA3 idx + (m + 1) : ℤ) : ℝ) + 1) := by
        have ht : triF3' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF3' (triCenter idx) < 2 ↔
            (triF3' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF3' (triCenter idx)) * Λ < 2 * Λ :=
          ⟨fun h ↦ mul_lt_mul_of_pos_right h hp, fun h ↦ lt_of_mul_lt_mul_right h hp.le⟩
        rw [hm3] at ht; dsimp [Λ] at ht; push_cast
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), h3],
          fun h ↦ by linarith [ht.mpr (by linarith), h3]⟩
      exact and_congr c1 (and_congr c2 c3)
    · have hn := hLneg hm
      have lt_neg : ∀ {a b : ℝ}, a < b ↔ b * Λ < a * Λ := fun {a b} ↦
        ⟨fun h ↦ mul_lt_mul_of_neg_right h hn, fun h ↦ by
          by_contra hle; rw [not_lt] at hle
          exact absurd (mul_le_mul_of_nonpos_right hle hn.le) h.not_ge⟩
      have c1 : triF1' (triCenter idx) - 1 < triF1' (dilateFrom (triCenter idx) Λ⁻¹ y) ↔
          triF1' y < 3 * ((triA1 idx + -(m + 1) : ℤ) : ℝ) := by
        have ht : -1 < triF1' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF1' (triCenter idx) ↔
            (triF1' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF1' (triCenter idx)) * Λ < -1 * Λ :=
          lt_neg
        rw [hm1] at ht; dsimp [Λ] at ht; push_cast
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), h1],
          fun h ↦ by linarith [ht.mpr (by linarith), h1]⟩
      have c2 : triF2' (dilateFrom (triCenter idx) Λ⁻¹ y) < triF2' (triCenter idx) + 2 ↔
          3 * (2 * ((triA2 idx - -(m + 1) : ℤ) : ℝ) + 1) < triF2' y := by
        have ht : triF2' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF2' (triCenter idx) < 2 ↔
            2 * Λ < (triF2' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF2' (triCenter idx)) * Λ :=
          lt_neg
        rw [hm2] at ht; dsimp [Λ] at ht; push_cast
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), h2],
          fun h ↦ by linarith [ht.mpr (by linarith), h2]⟩
      have c3 : triF3' (dilateFrom (triCenter idx) Λ⁻¹ y) < triF3' (triCenter idx) + 2 ↔
          3 * (2 * ((triA3 idx - -(m + 1) : ℤ) : ℝ) + 1) < triF3' y := by
        have ht : triF3' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF3' (triCenter idx) < 2 ↔
            2 * Λ < (triF3' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF3' (triCenter idx)) * Λ :=
          lt_neg
        rw [hm3] at ht; dsimp [Λ] at ht; push_cast
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), h3],
          fun h ↦ by linarith [ht.mpr (by linarith), h3]⟩
      exact and_congr c1 (and_congr c2 c3)
  · obtain ⟨_, hc1, hc2, hc3⟩ := (triCenterY_eq_triA idx).2 hk
    rw [hk] at hf1 hf2 hf3
    have h1 : triF1' (triCenter idx) = 3 * (triA1 idx : ℝ) + 2 := by rw [hf1]; exact_mod_cast hc1
    have h2 : triF2' (triCenter idx) = 6 * (triA2 idx : ℝ) - 1 := by rw [hf2]; exact_mod_cast hc2
    have h3 : triF3' (triCenter idx) = 6 * (triA3 idx : ℝ) - 1 := by rw [hf3]; exact_mod_cast hc3
    split_ifs with hm
    · have hp := hLpos hm
      have c1 : triF1' (dilateFrom (triCenter idx) Λ⁻¹ y) < triF1' (triCenter idx) + 1 ↔
          triF1' y < 3 * ((triA1 idx + 1 + (m + 1) : ℤ) : ℝ) := by
        have ht : triF1' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF1' (triCenter idx) < 1 ↔
            (triF1' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF1' (triCenter idx)) * Λ < 1 * Λ :=
          ⟨fun h ↦ mul_lt_mul_of_pos_right h hp, fun h ↦ lt_of_mul_lt_mul_right h hp.le⟩
        rw [hm1] at ht; dsimp [Λ] at ht; push_cast
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), h1],
          fun h ↦ by linarith [ht.mpr (by linarith), h1]⟩
      have c2 : triF2' (triCenter idx) - 2 < triF2' (dilateFrom (triCenter idx) Λ⁻¹ y) ↔
          3 * (2 * ((triA2 idx - 1 - (m + 1) : ℤ) : ℝ) + 1) < triF2' y := by
        have ht : -2 < triF2' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF2' (triCenter idx) ↔
            -2 * Λ < (triF2' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF2' (triCenter idx)) * Λ :=
          ⟨fun h ↦ mul_lt_mul_of_pos_right h hp, fun h ↦ lt_of_mul_lt_mul_right h hp.le⟩
        rw [hm2] at ht; dsimp [Λ] at ht; push_cast
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), h2],
          fun h ↦ by linarith [ht.mpr (by linarith), h2]⟩
      have c3 : triF3' (triCenter idx) - 2 < triF3' (dilateFrom (triCenter idx) Λ⁻¹ y) ↔
          3 * (2 * ((triA3 idx - 1 - (m + 1) : ℤ) : ℝ) + 1) < triF3' y := by
        have ht : -2 < triF3' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF3' (triCenter idx) ↔
            -2 * Λ < (triF3' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF3' (triCenter idx)) * Λ :=
          ⟨fun h ↦ mul_lt_mul_of_pos_right h hp, fun h ↦ lt_of_mul_lt_mul_right h hp.le⟩
        rw [hm3] at ht; dsimp [Λ] at ht; push_cast
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), h3],
          fun h ↦ by linarith [ht.mpr (by linarith), h3]⟩
      exact and_congr c1 (and_congr c2 c3)
    · have hn := hLneg hm
      have lt_neg : ∀ {a b : ℝ}, a < b ↔ b * Λ < a * Λ := fun {a b} ↦
        ⟨fun h ↦ mul_lt_mul_of_neg_right h hn, fun h ↦ by
          by_contra hle; rw [not_lt] at hle
          exact absurd (mul_le_mul_of_nonpos_right hle hn.le) h.not_ge⟩
      have c1 : triF1' (dilateFrom (triCenter idx) Λ⁻¹ y) < triF1' (triCenter idx) + 1 ↔
          3 * ((triA1 idx + 1 - -(m + 1) : ℤ) : ℝ) < triF1' y := by
        have ht : triF1' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF1' (triCenter idx) < 1 ↔
            1 * Λ < (triF1' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF1' (triCenter idx)) * Λ :=
          lt_neg
        rw [hm1] at ht; dsimp [Λ] at ht; push_cast
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), h1],
          fun h ↦ by linarith [ht.mpr (by linarith), h1]⟩
      have c2 : triF2' (triCenter idx) - 2 < triF2' (dilateFrom (triCenter idx) Λ⁻¹ y) ↔
          triF2' y < 3 * (2 * ((triA2 idx - 1 + -(m + 1) : ℤ) : ℝ) + 1) := by
        have ht : -2 < triF2' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF2' (triCenter idx) ↔
            (triF2' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF2' (triCenter idx)) * Λ < -2 * Λ :=
          lt_neg
        rw [hm2] at ht; dsimp [Λ] at ht; push_cast
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), h2],
          fun h ↦ by linarith [ht.mpr (by linarith), h2]⟩
      have c3 : triF3' (triCenter idx) - 2 < triF3' (dilateFrom (triCenter idx) Λ⁻¹ y) ↔
          triF3' y < 3 * (2 * ((triA3 idx - 1 + -(m + 1) : ℤ) : ℝ) + 1) := by
        have ht : -2 < triF3' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF3' (triCenter idx) ↔
            (triF3' (dilateFrom (triCenter idx) Λ⁻¹ y) - triF3' (triCenter idx)) * Λ < -2 * Λ :=
          lt_neg
        rw [hm3] at ht; dsimp [Λ] at ht; push_cast
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), h3],
          fun h ↦ by linarith [ht.mpr (by linarith), h3]⟩
      exact and_congr c1 (and_congr c2 c3)

/-- Exact characterization of the `|4 + 3m|^2` preimage tiles covering `triInterior idx'`. -/
theorem mem_triPreimagesMod3 (m : ℤ) (idx idx' : TriIndex) :
    idx ∈ triPreimagesMod3 m idx' ↔
      triInterior idx' ⊆ triMap (4 + 3 * (m : ℝ)) '' triInterior idx := by
  have hstep1 : (triInterior idx' ⊆ triMap (4 + 3 * (m : ℝ)) '' triInterior idx) ↔
      triCenter idx' ∈ triMap (4 + 3 * (m : ℝ)) '' triInterior idx := by
    constructor
    · intro hsub; exact hsub (triCenter_mem_triInterior idx')
    · intro hctr
      rcases triInterior_subset_or_disjoint_dilated m idx idx' with hsub | hdisj
      · exact hsub
      · exact False.elim ((Set.disjoint_left.mp hdisj) (triCenter_mem_triInterior idx') hctr)
  rw [hstep1, mem_dilated_triInterior_iff_triA]
  obtain ⟨hf1', hf2', hf3'⟩ := triF'_triCenter idx'
  have hrel_up : idx'.1 = .up →
      triF1' (triCenter idx') = 3 * (triA1 idx' : ℝ) + 1 ∧
      triF2' (triCenter idx') = 6 * (triA2 idx' : ℝ) + 1 ∧
      triF3' (triCenter idx') = 6 * (triA3 idx' : ℝ) + 1 := fun hk' ↦ by
    obtain ⟨_, hc1, hc2, hc3⟩ := (triCenterY_eq_triA idx').1 hk'
    refine ⟨?_, ?_, ?_⟩
    · rw [hf1', hk']; exact_mod_cast hc1
    · rw [hf2', hk']; exact_mod_cast hc2
    · rw [hf3', hk']; exact_mod_cast hc3
  have hrel_down : idx'.1 = .down →
      triF1' (triCenter idx') = 3 * (triA1 idx' : ℝ) + 2 ∧
      triF2' (triCenter idx') = 6 * (triA2 idx' : ℝ) - 1 ∧
      triF3' (triCenter idx') = 6 * (triA3 idx' : ℝ) - 1 := fun hk' ↦ by
    obtain ⟨_, hc1, hc2, hc3⟩ := (triCenterY_eq_triA idx').2 hk'
    refine ⟨?_, ?_, ?_⟩
    · rw [hf1', hk']; exact_mod_cast hc1
    · rw [hf2', hk']; exact_mod_cast hc2
    · rw [hf3', hk']; exact_mod_cast hc3
  have ha_up := (triCenterY_eq_triA idx).1
  have ha_down := (triCenterY_eq_triA idx).2
  have ha'_up := (triCenterY_eq_triA idx').1
  have ha'_down := (triCenterY_eq_triA idx').2
  have hmem_map : ∀ {k₀ : TriKind} {b₂ b₃ : ℤ},
      (idx = aToTri (k₀, b₂, b₃)) ↔
        (idx.1 = k₀ ∧ triA2 idx = b₂ ∧ triA3 idx = b₃) := fun {k₀ b₂ b₃} ↦ by
    constructor
    · rintro rfl; exact aToTri_right_inv (k₀, b₂, b₃)
    · rintro ⟨h1, h2, h3⟩; rw [← h1, ← h2, ← h3, aToTri_left_inv]
  dsimp [triPreimagesMod3]
  split_ifs with hm
  · simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨⟨u, v⟩, huv, hid⟩ | ⟨⟨u, v⟩, huv, hid⟩)
      · rw [mem_triPairBound] at huv
        obtain ⟨hk, ha2, ha3⟩ := (hmem_map).mp hid.symm
        obtain ⟨ha, _, _, _⟩ := ha_up hk
        simp only [hk]
        cases hk' : idx'.1
        · obtain ⟨g1, g2, g3⟩ := hrel_up hk'; obtain ⟨ha', _, _, _⟩ := ha'_up hk'
          simp only [hk'] at huv
          rw [g1, g2, g3]; refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> omega
        · obtain ⟨g1, g2, g3⟩ := hrel_down hk'; obtain ⟨ha', _, _, _⟩ := ha'_down hk'
          simp only [hk'] at huv
          rw [g1, g2, g3]; refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> omega
      · rw [mem_triPairBound] at huv
        obtain ⟨hk, ha2, ha3⟩ := (hmem_map).mp hid.symm
        obtain ⟨ha, _, _, _⟩ := ha_down hk
        simp only [hk]
        cases hk' : idx'.1
        · obtain ⟨g1, g2, g3⟩ := hrel_up hk'; obtain ⟨ha', _, _, _⟩ := ha'_up hk'
          simp only [hk'] at huv
          rw [g1, g2, g3]; refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> omega
        · obtain ⟨g1, g2, g3⟩ := hrel_down hk'; obtain ⟨ha', _, _, _⟩ := ha'_down hk'
          simp only [hk'] at huv
          rw [g1, g2, g3]; refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> omega
    · intro hcond
      cases hk : idx.1
      · left
        obtain ⟨ha, _, _, _⟩ := ha_up hk
        simp only [hk] at hcond
        cases hk' : idx'.1
        · obtain ⟨g1, g2, g3⟩ := hrel_up hk'; obtain ⟨ha', _, _, _⟩ := ha'_up hk'
          rw [g1, g2, g3] at hcond; norm_cast at hcond
          have hu_nn : 0 ≤ triA2 idx - (triA2 idx' - (m + 1)) := by omega
          have hv_nn : 0 ≤ triA3 idx - (triA3 idx' - (m + 1)) := by omega
          refine ⟨((triA2 idx - (triA2 idx' - (m + 1))).toNat,
              (triA3 idx - (triA3 idx' - (m + 1))).toNat),
            mem_triPairBound.mpr ⟨by linarith, ?_⟩,
            (hmem_map.mpr ⟨hk, ?_, ?_⟩).symm⟩
          · simp only [Int.toNat_of_nonneg hu_nn, Int.toNat_of_nonneg hv_nn]; linarith
          · simp only [Int.toNat_of_nonneg hu_nn]; ring
          · simp only [Int.toNat_of_nonneg hv_nn]; ring
        · obtain ⟨g1, g2, g3⟩ := hrel_down hk'; obtain ⟨ha', _, _, _⟩ := ha'_down hk'
          rw [g1, g2, g3] at hcond; norm_cast at hcond
          have hu_nn : 0 ≤ triA2 idx - (triA2 idx' - (m + 1)) := by omega
          have hv_nn : 0 ≤ triA3 idx - (triA3 idx' - (m + 1)) := by omega
          refine ⟨((triA2 idx - (triA2 idx' - (m + 1))).toNat,
              (triA3 idx - (triA3 idx' - (m + 1))).toNat),
            mem_triPairBound.mpr ⟨by linarith, ?_⟩,
            (hmem_map.mpr ⟨hk, ?_, ?_⟩).symm⟩
          · simp only [Int.toNat_of_nonneg hu_nn, Int.toNat_of_nonneg hv_nn]; linarith
          · simp only [Int.toNat_of_nonneg hu_nn]; ring
          · simp only [Int.toNat_of_nonneg hv_nn]; ring
      · right
        obtain ⟨ha, _, _, _⟩ := ha_down hk
        simp only [hk] at hcond
        cases hk' : idx'.1
        · obtain ⟨g1, g2, g3⟩ := hrel_up hk'; obtain ⟨ha', _, _, _⟩ := ha'_up hk'
          rw [g1, g2, g3] at hcond; norm_cast at hcond
          have hu_nn : 0 ≤ triA2 idx' + (m + 1) - triA2 idx := by omega
          have hv_nn : 0 ≤ triA3 idx' + (m + 1) - triA3 idx := by omega
          refine ⟨((triA2 idx' + (m + 1) - triA2 idx).toNat,
              (triA3 idx' + (m + 1) - triA3 idx).toNat),
            mem_triPairBound.mpr ⟨by linarith, ?_⟩,
            (hmem_map.mpr ⟨hk, ?_, ?_⟩).symm⟩
          · simp only [Int.toNat_of_nonneg hu_nn, Int.toNat_of_nonneg hv_nn]; linarith
          · simp only [Int.toNat_of_nonneg hu_nn]; ring
          · simp only [Int.toNat_of_nonneg hv_nn]; ring
        · obtain ⟨g1, g2, g3⟩ := hrel_down hk'; obtain ⟨ha', _, _, _⟩ := ha'_down hk'
          rw [g1, g2, g3] at hcond; norm_cast at hcond
          have hu_nn : 0 ≤ triA2 idx' + (m + 1) - triA2 idx := by omega
          have hv_nn : 0 ≤ triA3 idx' + (m + 1) - triA3 idx := by omega
          refine ⟨((triA2 idx' + (m + 1) - triA2 idx).toNat,
              (triA3 idx' + (m + 1) - triA3 idx).toNat),
            mem_triPairBound.mpr ⟨by linarith, ?_⟩,
            (hmem_map.mpr ⟨hk, ?_, ?_⟩).symm⟩
          · simp only [Int.toNat_of_nonneg hu_nn, Int.toNat_of_nonneg hv_nn]; linarith
          · simp only [Int.toNat_of_nonneg hu_nn]; ring
          · simp only [Int.toNat_of_nonneg hv_nn]; ring
  · let K : ℤ := -(m + 1)
    have hK_ge : 1 ≤ K := by omega
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨⟨u, v⟩, huv, hid⟩ | ⟨⟨u, v⟩, huv, hid⟩)
      · rw [mem_triPairBound] at huv
        obtain ⟨hk, ha2, ha3⟩ := (hmem_map).mp hid.symm
        obtain ⟨ha, _, _, _⟩ := ha_up hk
        simp only [hk]
        cases hk' : idx'.1
        · obtain ⟨g1, g2, g3⟩ := hrel_up hk'; obtain ⟨ha', _, _, _⟩ := ha'_up hk'
          simp only [hk'] at huv
          rw [g1, g2, g3]; refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> omega
        · obtain ⟨g1, g2, g3⟩ := hrel_down hk'; obtain ⟨ha', _, _, _⟩ := ha'_down hk'
          simp only [hk'] at huv
          rw [g1, g2, g3]; refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> omega
      · rw [mem_triPairBound] at huv
        obtain ⟨hk, ha2, ha3⟩ := (hmem_map).mp hid.symm
        obtain ⟨ha, _, _, _⟩ := ha_down hk
        simp only [hk]
        cases hk' : idx'.1
        · obtain ⟨g1, g2, g3⟩ := hrel_up hk'; obtain ⟨ha', _, _, _⟩ := ha'_up hk'
          simp only [hk'] at huv
          rw [g1, g2, g3]; refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> omega
        · obtain ⟨g1, g2, g3⟩ := hrel_down hk'; obtain ⟨ha', _, _, _⟩ := ha'_down hk'
          simp only [hk'] at huv
          rw [g1, g2, g3]; refine ⟨?_, ?_, ?_⟩ <;> norm_cast <;> omega
    · intro hcond
      cases hk : idx.1
      · left
        obtain ⟨ha, _, _, _⟩ := ha_up hk
        simp only [hk] at hcond
        cases hk' : idx'.1
        · obtain ⟨g1, g2, g3⟩ := hrel_up hk'; obtain ⟨ha', _, _, _⟩ := ha'_up hk'
          rw [g1, g2, g3] at hcond; norm_cast at hcond
          have hu_nn : 0 ≤ triA2 idx' + K - 1 - triA2 idx := by omega
          have hv_nn : 0 ≤ triA3 idx' + K - 1 - triA3 idx := by omega
          refine ⟨((triA2 idx' + K - 1 - triA2 idx).toNat,
              (triA3 idx' + K - 1 - triA3 idx).toNat),
            mem_triPairBound.mpr ⟨by linarith, ?_⟩,
            (hmem_map.mpr ⟨hk, ?_, ?_⟩).symm⟩
          · simp only [Int.toNat_of_nonneg hu_nn, Int.toNat_of_nonneg hv_nn]; linarith
          · simp only [Int.toNat_of_nonneg hu_nn]; ring
          · simp only [Int.toNat_of_nonneg hv_nn]; ring
        · obtain ⟨g1, g2, g3⟩ := hrel_down hk'; obtain ⟨ha', _, _, _⟩ := ha'_down hk'
          rw [g1, g2, g3] at hcond; norm_cast at hcond
          have hu_nn : 0 ≤ triA2 idx' + K - 1 - triA2 idx := by omega
          have hv_nn : 0 ≤ triA3 idx' + K - 1 - triA3 idx := by omega
          refine ⟨((triA2 idx' + K - 1 - triA2 idx).toNat,
              (triA3 idx' + K - 1 - triA3 idx).toNat),
            mem_triPairBound.mpr ⟨by linarith, ?_⟩,
            (hmem_map.mpr ⟨hk, ?_, ?_⟩).symm⟩
          · simp only [Int.toNat_of_nonneg hu_nn, Int.toNat_of_nonneg hv_nn]; linarith
          · simp only [Int.toNat_of_nonneg hu_nn]; ring
          · simp only [Int.toNat_of_nonneg hv_nn]; ring
      · right
        obtain ⟨ha, _, _, _⟩ := ha_down hk
        simp only [hk] at hcond
        cases hk' : idx'.1
        · obtain ⟨g1, g2, g3⟩ := hrel_up hk'; obtain ⟨ha', _, _, _⟩ := ha'_up hk'
          rw [g1, g2, g3] at hcond; norm_cast at hcond
          have hu_nn : 0 ≤ triA2 idx - (triA2 idx' - K + 1) := by omega
          have hv_nn : 0 ≤ triA3 idx - (triA3 idx' - K + 1) := by omega
          refine ⟨((triA2 idx - (triA2 idx' - K + 1)).toNat,
              (triA3 idx - (triA3 idx' - K + 1)).toNat),
            mem_triPairBound.mpr ⟨by linarith, ?_⟩,
            (hmem_map.mpr ⟨hk, ?_, ?_⟩).symm⟩
          · simp only [Int.toNat_of_nonneg hu_nn, Int.toNat_of_nonneg hv_nn]; linarith
          · simp only [Int.toNat_of_nonneg hu_nn]; ring
          · simp only [Int.toNat_of_nonneg hv_nn]; ring
        · obtain ⟨g1, g2, g3⟩ := hrel_down hk'; obtain ⟨ha', _, _, _⟩ := ha'_down hk'
          rw [g1, g2, g3] at hcond; norm_cast at hcond
          have hu_nn : 0 ≤ triA2 idx - (triA2 idx' - K + 1) := by omega
          have hv_nn : 0 ≤ triA3 idx - (triA3 idx' - K + 1) := by omega
          refine ⟨((triA2 idx - (triA2 idx' - K + 1)).toNat,
              (triA3 idx - (triA3 idx' - K + 1)).toNat),
            mem_triPairBound.mpr ⟨by linarith, ?_⟩,
            (hmem_map.mpr ⟨hk, ?_, ?_⟩).symm⟩
          · simp only [Int.toNat_of_nonneg hu_nn, Int.toNat_of_nonneg hv_nn]; linarith
          · simp only [Int.toNat_of_nonneg hu_nn]; ring
          · simp only [Int.toNat_of_nonneg hv_nn]; ring

end Papers.arxiv_2501_00182

end
