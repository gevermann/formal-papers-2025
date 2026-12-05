module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.PlanarBilinearBox

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symbolic Algebraic Evaluation of `18 × 52` Bilinearization Boxes

This module proves symbolic correctness (`BoxEvalAt`) of the three `18 × 52` disk-gadget
blueprints (`bpA`, `bpB`, `bpL`) defined in `PlanarBilinearBox.lean` over any commutative ring
`F`, establishing both exact output-port polynomials `(vx, vy, vxy)` and exact input polynomials
to every `.mul` gate inside each box.

## Main definitions

* `BoxEvalAt`: local polynomial semantics of a `CellSpec` blueprint on `Fin (18 * 52)`.

## Main results

* `eval_bpA`: exact output and `.mul`-input evaluation of the non-alternating box `bpA`.
* `eval_bpL`: exact output evaluation of the leaf box `bpL`.
* `eval_bpB`: exact output and `.mul`-input evaluation of the alternating box `bpB`.
-/

public section

namespace Papers.arxiv_2509_11322

open MvPolynomial

section BoxEval

variable {F : Type*} [CommRing F] {n : ℕ}

/-- Local semantics of a `CellSpec` box on `Fin (18 * 52)`. -/
@[expose] def BoxEvalAt (bp : Fin (18 * 52) → CellSpec) (al be ga : F)
    (xLeaf yLeaf : MvPolynomial (Fin n ⊕ Fin n) F)
    (inVal : Fin 4 → Fin 3 → MvPolynomial (Fin n ⊕ Fin n) F)
    (val : Fin (18 * 52) → MvPolynomial (Fin n ⊕ Fin n) F) : Prop :=
  ∀ p : Fin (18 * 52),
    match bp p with
    | .empty => val p = 0
    | .extIn port lane => val p = inVal port lane
    | .leafX => val p = xLeaf
    | .leafY => val p = yLeaf
    | .copy s => val p = val s
    | .add s1 s2 w1 w2 =>
        val p = C (w1.eval al be ga) * val s1 + C (w2.eval al be ga) * val s2
    | .mul s1 s2 => val p = (C ga * val s1) * val s2

private lemma bpt_congr {r₁ c₁ r₂ c₂ : ℕ} {hr₁ : r₁ < 18} {hc₁ : c₁ < 52}
    {hr₂ : r₂ < 18} {hc₂ : c₂ < 52} (hr : r₁ = r₂) (hc : c₁ = c₂) :
    bpt r₁ c₁ hr₁ hc₁ = bpt r₂ c₂ hr₂ hc₂ := by
  subst hr; subst hc; rfl

private lemma eval_copy {bp al be ga xL yL inV val}
    (he : BoxEvalAt (F := F) (n := n) bp al be ga xL yL inV val)
    {p s : Fin (18 * 52)} (hp : bp p = .copy s) : val p = val s := by
  have := he p; rwa [hp] at this

private lemma eval_add {bp al be ga xL yL inV val}
    (he : BoxEvalAt (F := F) (n := n) bp al be ga xL yL inV val)
    {p s1 s2 : Fin (18 * 52)} {w1 w2 : WTag} (hp : bp p = .add s1 s2 w1 w2) :
    val p = C (w1.eval al be ga) * val s1 + C (w2.eval al be ga) * val s2 := by
  have := he p; rwa [hp] at this

private lemma eval_mul {bp al be ga xL yL inV val}
    (he : BoxEvalAt (F := F) (n := n) bp al be ga xL yL inV val)
    {p s1 s2 : Fin (18 * 52)} (hp : bp p = .mul s1 s2) :
    val p = (C ga * val s1) * val s2 := by
  have := he p; rwa [hp] at this

private lemma eval_swap_pair {val : Fin (18 * 52) → MvPolynomial (Fin n ⊕ Fin n) F}
    {a b : MvPolynomial (Fin n ⊕ Fin n) F} {p00 p10 p01 p11 p02 p12 p03 p13 : Fin (18 * 52)}
    (h00 : val p00 = a) (h10 : val p10 = b)
    (h01 : val p01 = val p00)
    (h11 : val p11 = C (1 : F) * val p00 + C (1 : F) * val p10)
    (h12 : val p12 = val p11)
    (h02 : val p02 = C (1 : F) * val p12 + C (-1 : F) * val p01)
    (h03 : val p03 = val p02)
    (h13 : val p13 = C (1 : F) * val p12 + C (-1 : F) * val p02) :
    val p03 = b ∧ val p13 = a := by
  rw [h03, h13, h02, h12, h11, h01, h00, h10]
  simp only [map_one, map_neg, one_mul]
  constructor <;> ring

private lemma eval_copy3 {val : Fin (18 * 52) → MvPolynomial (Fin n ⊕ Fin n) F}
    {p0 p1 p2 p3 : Fin (18 * 52)}
    (h1 : val p1 = val p0) (h2 : val p2 = val p1) (h3 : val p3 = val p2) :
    val p3 = val p0 := h3.trans (h2.trans h1)

private lemma orElse_none_left {α : Type*} (x : Option α) : (none <|> x) = x := rfl

private lemma orElse_none_right {α : Type*} (x : Option α) : (x <|> none) = x := by
  cases x <;> rfl

private lemma eval_swapRound {bp al be ga xL yL inV val}
    (he : BoxEvalAt (F := F) (n := n) bp al be ga xL yL inV val)
    (T : Fin (18 * 52) → Fin (18 * 52)) (c0 nTracks : ℕ) (swaps : List ℕ)
    (hc0 : c0 + 3 < 52) (hn : nTracks ≤ 18)
    (hdisj : ∀ r ∈ swaps, r + 1 < nTracks ∧ (r + 1) ∉ swaps ∧ (r = 0 ∨ (r - 1) ∉ swaps))
    (hmatch : ∀ r c (hr : r < nTracks) (hc : c0 < c ∧ c ≤ c0 + 3),
      let p := T (bpt r c (by omega) (by omega))
      (r ∈ swaps →
        (c = c0 + 1 → bp p = .copy (T (bpt r c0 (by omega) (by omega)))) ∧
        (c = c0 + 2 → (hrt : r + 1 < 18) →
          bp p = .add (T (bpt (r + 1) (c0 + 2) hrt (by omega)))
            (T (bpt r (c0 + 1) (by omega) (by omega))) .one .negOne) ∧
        (c = c0 + 3 → bp p = .copy (T (bpt r (c0 + 2) (by omega) (by omega))))) ∧
      (r ∉ swaps → 0 < r → (r - 1) ∈ swaps →
        (c = c0 + 1 → bp p = .add (T (bpt (r - 1) c0 (by omega) (by omega)))
          (T (bpt r c0 (by omega) (by omega))) .one .one) ∧
        (c = c0 + 2 → bp p = .copy (T (bpt r (c0 + 1) (by omega) (by omega)))) ∧
        (c = c0 + 3 → bp p = .add (T (bpt r (c0 + 2) (by omega) (by omega)))
          (T (bpt (r - 1) (c0 + 2) (by omega) (by omega))) .one .negOne)) ∧
      (r ∉ swaps → (r = 0 ∨ (r - 1) ∉ swaps) →
        bp p = .copy (T (bpt r (c - 1) (by omega) (by omega))))) :
    ∀ r (hr : r < nTracks),
      val (T (bpt r (c0 + 3) (by omega) (by omega))) =
        if h : r ∈ swaps then
          val (T (bpt (r + 1) c0 (by have := (hdisj r h).1; omega) (by omega)))
        else if h' : 0 < r ∧ (r - 1) ∈ swaps then
          val (T (bpt (r - 1) c0 (by omega) (by omega)))
        else val (T (bpt r c0 (by omega) (by omega))) := by
  intro r hr
  by_cases htop : r ∈ swaps
  · rw [dite_eq_left htop]
    have hnd := hdisj r htop
    have hrt : r + 1 < 18 := by omega
    have hsub : r + 1 - 1 = r := by omega
    have hm1 := ((hmatch (r + 1) (c0 + 1) hnd.1 (by omega)).2.1 hnd.2.1 (by omega)
      (hsub.symm ▸ htop)).1 rfl
    have hm2 := ((hmatch (r + 1) (c0 + 2) hnd.1 (by omega)).2.1 hnd.2.1 (by omega)
      (hsub.symm ▸ htop)).2.1 rfl
    have hm3 := ((hmatch (r + 1) (c0 + 3) hnd.1 (by omega)).2.1 hnd.2.1 (by omega)
      (hsub.symm ▸ htop)).2.2 rfl
    have h11 : val (T (bpt (r + 1) (c0 + 1) hrt (by omega))) =
        C (1 : F) * val (T (bpt r c0 (by omega) (by omega))) +
          C (1 : F) * val (T (bpt (r + 1) c0 hrt (by omega))) := by
      have hev := eval_add he hm1
      rw [bpt_congr hsub rfl] at hev; exact hev
    have h13 : val (T (bpt (r + 1) (c0 + 3) hrt (by omega))) =
        C (1 : F) * val (T (bpt (r + 1) (c0 + 2) hrt (by omega))) +
          C (-1 : F) * val (T (bpt r (c0 + 2) (by omega) (by omega))) := by
      have hev := eval_add he hm3
      rw [bpt_congr hsub rfl] at hev; exact hev
    have h01 := eval_copy he (((hmatch r (c0 + 1) hr (by omega)).1 htop).1 rfl)
    have h12 := eval_copy he hm2
    have h02 : val (T (bpt r (c0 + 2) (by omega) (by omega))) =
        C (1 : F) * val (T (bpt (r + 1) (c0 + 2) hrt (by omega))) +
          C (-1 : F) * val (T (bpt r (c0 + 1) (by omega) (by omega))) := by
      simpa using eval_add he (((hmatch r (c0 + 2) hr (by omega)).1 htop).2.1 rfl hrt)
    have h03 := eval_copy he (((hmatch r (c0 + 3) hr (by omega)).1 htop).2.2 rfl)
    exact (eval_swap_pair (a := val (T (bpt r c0 (by omega) (by omega))))
      (b := val (T (bpt (r + 1) c0 hrt (by omega)))) rfl rfl
      h01 h11 h12 h02 h03 h13).1
  · rw [dite_eq_right htop]
    by_cases hbot : 0 < r ∧ (r - 1) ∈ swaps
    · rw [dite_eq_left hbot]
      have hrm : r - 1 + 1 = r := by omega
      have hrt : r - 1 + 1 < 18 := by omega
      have h01 := eval_copy he (((hmatch (r - 1) (c0 + 1) (by omega) (by omega)).1 hbot.2).1 rfl)
      have h11 : val (T (bpt r (c0 + 1) (by omega) (by omega))) =
          C (1 : F) * val (T (bpt (r - 1) c0 (by omega) (by omega))) +
            C (1 : F) * val (T (bpt r c0 (by omega) (by omega))) := by
        simpa using
          eval_add he (((hmatch r (c0 + 1) hr (by omega)).2.1 htop hbot.1 hbot.2).1 rfl)
      have h12 := eval_copy he (((hmatch r (c0 + 2) hr (by omega)).2.1 htop hbot.1 hbot.2).2.1 rfl)
      have h02 : val (T (bpt (r - 1) (c0 + 2) (by omega) (by omega))) =
          C (1 : F) * val (T (bpt r (c0 + 2) (by omega) (by omega))) +
            C (-1 : F) * val (T (bpt (r - 1) (c0 + 1) (by omega) (by omega))) := by
        have hev := eval_add he
          (((hmatch (r - 1) (c0 + 2) (by omega) (by omega)).1 hbot.2).2.1 rfl hrt)
        rw [bpt_congr hrm rfl] at hev; simpa using hev
      have h03 := eval_copy he (((hmatch (r - 1) (c0 + 3) (by omega) (by omega)).1 hbot.2).2.2 rfl)
      have h13 : val (T (bpt r (c0 + 3) (by omega) (by omega))) =
          C (1 : F) * val (T (bpt r (c0 + 2) (by omega) (by omega))) +
            C (-1 : F) * val (T (bpt (r - 1) (c0 + 2) (by omega) (by omega))) := by
        simpa using
          eval_add he (((hmatch r (c0 + 3) hr (by omega)).2.1 htop hbot.1 hbot.2).2.2 rfl)
      exact (eval_swap_pair (a := val (T (bpt (r - 1) c0 (by omega) (by omega))))
        (b := val (T (bpt r c0 (by omega) (by omega)))) rfl rfl
        h01 h11 h12 h02 h03 h13).2
    · rw [dite_eq_right hbot]
      have hno : r = 0 ∨ (r - 1) ∉ swaps := by
        by_cases h0 : r = 0
        · exact Or.inl h0
        · exact Or.inr fun hm => hbot ⟨Nat.pos_of_ne_zero h0, hm⟩
      have h1 : val (T (bpt r (c0 + 1) (by omega) (by omega))) =
          val (T (bpt r c0 (by omega) (by omega))) := by
        have hev := eval_copy he ((hmatch r (c0 + 1) hr (by omega)).2.2 htop hno)
        rw [bpt_congr rfl (by omega : c0 + 1 - 1 = c0)] at hev; exact hev
      have h2 : val (T (bpt r (c0 + 2) (by omega) (by omega))) =
          val (T (bpt r (c0 + 1) (by omega) (by omega))) := by
        have hev := eval_copy he ((hmatch r (c0 + 2) hr (by omega)).2.2 htop hno)
        rw [bpt_congr rfl (by omega : c0 + 2 - 1 = c0 + 1)] at hev; exact hev
      have h3 : val (T (bpt r (c0 + 3) (by omega) (by omega))) =
          val (T (bpt r (c0 + 2) (by omega) (by omega))) := by
        have hev := eval_copy he ((hmatch r (c0 + 3) hr (by omega)).2.2 htop hno)
        rw [bpt_congr rfl (by omega : c0 + 3 - 1 = c0 + 2)] at hev; exact hev
      exact eval_copy3 h1 h2 h3

private lemma eval_fork3 {bp al be ga xL yL inV val}
    (he : BoxEvalAt (F := F) (n := n) bp al be ga xL yL inV val)
    (T : Fin (18 * 52) → Fin (18 * 52)) (c0 : ℕ) (hc0 : c0 + 9 < 52)
    (a b d : MvPolynomial (Fin n ⊕ Fin n) F)
    (ha : val (T (bpt 0 c0 (by omega) (by omega))) = a)
    (hb : val (T (bpt 1 c0 (by omega) (by omega))) = b)
    (hd : val (T (bpt 2 c0 (by omega) (by omega))) = d)
    (hspec : ∀ r c (hr : r < 6) (hc : c0 < c ∧ c ≤ c0 + 9),
      match fork3Spec c0 hc0 r c with
      | some (.copy s) => bp (T (bpt r c (by omega) (by omega))) = .copy (T s)
      | some (.add s1 s2 w1 w2) =>
          bp (T (bpt r c (by omega) (by omega))) = .add (T s1) (T s2) w1 w2
      | _ => True) :
    val (T (bpt 0 (c0 + 9) (by omega) (by omega))) = a ∧
    val (T (bpt 1 (c0 + 9) (by omega) (by omega))) = b ∧
    val (T (bpt 2 (c0 + 9) (by omega) (by omega))) = d ∧
    val (T (bpt 3 (c0 + 9) (by omega) (by omega))) = a ∧
    val (T (bpt 4 (c0 + 9) (by omega) (by omega))) = b ∧
    val (T (bpt 5 (c0 + 9) (by omega) (by omega))) = d := by
  have hc_copy : ∀ r c (hr : r < 6) (hc : c0 < c ∧ c ≤ c0 + 9) s,
      fork3Spec c0 hc0 r c = some (.copy s) →
      val (T (bpt r c (by omega) (by omega))) = val (T s) := by
    intro r c hr hc s hs
    have hm := hspec r c hr hc; rw [hs] at hm; exact eval_copy he hm
  have h10 : val (T (bpt 0 (c0 + 1) (by omega) (by omega))) = a :=
    (hc_copy 0 (c0 + 1) (by omega) (by omega) _
      (by rw [fork3Spec_col1 _ _ _ (by omega)]; simp)).trans ha
  have h11 : val (T (bpt 1 (c0 + 1) (by omega) (by omega))) = b :=
    (hc_copy 1 (c0 + 1) (by omega) (by omega) _
      (by rw [fork3Spec_col1 _ _ _ (by omega)]; simp)).trans hb
  have h12 : val (T (bpt 2 (c0 + 1) (by omega) (by omega))) = d :=
    (hc_copy 2 (c0 + 1) (by omega) (by omega) _
      (by rw [fork3Spec_col1 _ _ _ (by omega)]; simp)).trans hd
  have h13 : val (T (bpt 3 (c0 + 1) (by omega) (by omega))) = d :=
    (hc_copy 3 (c0 + 1) (by omega) (by omega) _
      (by rw [fork3Spec_col1 _ _ _ (by omega)]; simp)).trans hd
  have h20 : val (T (bpt 0 (c0 + 2) (by omega) (by omega))) = a :=
    (hc_copy 0 (c0 + 2) (by omega) (by omega) _
      (by rw [fork3Spec_col2 _ _ _ (by omega)]; simp)).trans h10
  have h21 : val (T (bpt 1 (c0 + 2) (by omega) (by omega))) = b :=
    (hc_copy 1 (c0 + 2) (by omega) (by omega) _
      (by rw [fork3Spec_col2 _ _ _ (by omega)]; simp)).trans h11
  have h22 : val (T (bpt 2 (c0 + 2) (by omega) (by omega))) = b :=
    (hc_copy 2 (c0 + 2) (by omega) (by omega) _
      (by rw [fork3Spec_col2 _ _ _ (by omega)]; simp)).trans h11
  have h23 : val (T (bpt 3 (c0 + 2) (by omega) (by omega))) = d :=
    (hc_copy 3 (c0 + 2) (by omega) (by omega) _
      (by rw [fork3Spec_col2 _ _ _ (by omega)]; simp)).trans h12
  have h24 : val (T (bpt 4 (c0 + 2) (by omega) (by omega))) = d :=
    (hc_copy 4 (c0 + 2) (by omega) (by omega) _
      (by rw [fork3Spec_col2 _ _ _ (by omega)]; simp)).trans h13
  have h30 : val (T (bpt 0 (c0 + 3) (by omega) (by omega))) = a :=
    (hc_copy 0 (c0 + 3) (by omega) (by omega) _
      (by rw [fork3Spec_col3 _ _ _ (by omega)]; simp)).trans h20
  have h31 : val (T (bpt 1 (c0 + 3) (by omega) (by omega))) = a :=
    (hc_copy 1 (c0 + 3) (by omega) (by omega) _
      (by rw [fork3Spec_col3 _ _ _ (by omega)]; simp)).trans h20
  have h32 : val (T (bpt 2 (c0 + 3) (by omega) (by omega))) = b :=
    (hc_copy 2 (c0 + 3) (by omega) (by omega) _
      (by rw [fork3Spec_col3 _ _ _ (by omega)]; simp)).trans h21
  have h33 : val (T (bpt 3 (c0 + 3) (by omega) (by omega))) = b :=
    (hc_copy 3 (c0 + 3) (by omega) (by omega) _
      (by rw [fork3Spec_col3 _ _ _ (by omega)]; simp)).trans h22
  have h34 : val (T (bpt 4 (c0 + 3) (by omega) (by omega))) = d :=
    (hc_copy 4 (c0 + 3) (by omega) (by omega) _
      (by rw [fork3Spec_col3 _ _ _ (by omega)]; simp)).trans h23
  have h35 : val (T (bpt 5 (c0 + 3) (by omega) (by omega))) = d :=
    (hc_copy 5 (c0 + 3) (by omega) (by omega) _
      (by rw [fork3Spec_col3 _ _ _ (by omega)]; simp)).trans h24
  have hsw1 := eval_swapRound he T (c0 + 3) 6 [1, 3] (by omega) (by omega) (by decide)
    (fun r c hr hc => by
      have hm := hspec r c hr (by omega)
      rw [fork3Spec_round1 c0 hc0 hc] at hm
      have hsb := swapRoundSpec_in_bounds (c0 + 3) 6 [1, 3] (by omega) (by omega) hr hc
      refine ⟨fun htop => ?_, fun htop hpos hbot => ?_, fun htop hno => ?_⟩
      · refine ⟨fun h => ?_, fun h hrt => ?_, fun h => ?_⟩
        · rw [(hsb.1 htop).1 h] at hm; exact hm
        · rw [(hsb.1 htop).2.1 h hrt] at hm; exact hm
        · rw [(hsb.1 htop).2.2 h] at hm; exact hm
      · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · rw [(hsb.2.1 htop hpos hbot).1 h] at hm; exact hm
        · rw [(hsb.2.1 htop hpos hbot).2.1 h] at hm; exact hm
        · rw [(hsb.2.1 htop hpos hbot).2.2 h] at hm; exact hm
      · rw [hsb.2.2 htop hno] at hm; exact hm)
  have hsw2 := eval_swapRound he T (c0 + 6) 6 [2] (by omega) (by omega) (by decide)
    (fun r c hr hc => by
      have hm := hspec r c hr (by omega)
      rw [fork3Spec_round2 c0 hc0 hc] at hm
      have hsb := swapRoundSpec_in_bounds (c0 + 6) 6 [2] (by omega) (by omega) hr hc
      refine ⟨fun htop => ?_, fun htop hpos hbot => ?_, fun htop hno => ?_⟩
      · refine ⟨fun h => ?_, fun h hrt => ?_, fun h => ?_⟩
        · rw [(hsb.1 htop).1 h] at hm; exact hm
        · rw [(hsb.1 htop).2.1 h hrt] at hm; exact hm
        · rw [(hsb.1 htop).2.2 h] at hm; exact hm
      · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · rw [(hsb.2.1 htop hpos hbot).1 h] at hm; exact hm
        · rw [(hsb.2.1 htop hpos hbot).2.1 h] at hm; exact hm
        · rw [(hsb.2.1 htop hpos hbot).2.2 h] at hm; exact hm
      · rw [hsb.2.2 htop hno] at hm; exact hm)
  have h60 : val (T (bpt 0 (c0 + 6) (by omega) (by omega))) = a := by
    have h := hsw1 0 (by omega); simp only [List.mem_cons, List.not_mem_nil, or_false,
      OfNat.zero_ne_ofNat, Nat.lt_irrefl, false_and, ↓reduceDIte] at h
    exact (congrArg (val ∘ T) (bpt_congr rfl (by omega))).trans (h.trans h30)
  have h61 : val (T (bpt 1 (c0 + 6) (by omega) (by omega))) = b := by
    have h := hsw1 1 (by omega); simp only [List.mem_cons, true_or, ↓reduceDIte] at h
    exact (congrArg (val ∘ T) (bpt_congr rfl (by omega))).trans (h.trans h32)
  have h62 : val (T (bpt 2 (c0 + 6) (by omega) (by omega))) = a := by
    have h := hsw1 2 (by omega)
    have h1 : (2 : ℕ) ∉ ([1, 3] : List ℕ) := by decide
    have h2 : 0 < 2 ∧ 2 - 1 ∈ ([1, 3] : List ℕ) := by decide
    rw [dite_eq_right h1, dite_eq_left h2] at h
    exact (congrArg (val ∘ T) (bpt_congr rfl (by omega))).trans (h.trans h31)
  have h63 : val (T (bpt 3 (c0 + 6) (by omega) (by omega))) = d := by
    have h := hsw1 3 (by omega)
    have h1 : (3 : ℕ) ∈ ([1, 3] : List ℕ) := by decide
    rw [dite_eq_left h1] at h
    exact (congrArg (val ∘ T) (bpt_congr rfl (by omega))).trans (h.trans h34)
  have h64 : val (T (bpt 4 (c0 + 6) (by omega) (by omega))) = b := by
    have h := hsw1 4 (by omega)
    have h1 : (4 : ℕ) ∉ ([1, 3] : List ℕ) := by decide
    have h2 : 0 < 4 ∧ 4 - 1 ∈ ([1, 3] : List ℕ) := by decide
    rw [dite_eq_right h1, dite_eq_left h2] at h
    exact (congrArg (val ∘ T) (bpt_congr rfl (by omega))).trans (h.trans h33)
  have h65 : val (T (bpt 5 (c0 + 6) (by omega) (by omega))) = d := by
    have h := hsw1 5 (by omega)
    have h1 : (5 : ℕ) ∉ ([1, 3] : List ℕ) := by decide
    have h2 : ¬ (0 < 5 ∧ 5 - 1 ∈ ([1, 3] : List ℕ)) := by decide
    rw [dite_eq_right h1, dite_eq_right h2] at h
    exact (congrArg (val ∘ T) (bpt_congr rfl (by omega))).trans (h.trans h35)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hsw2 0 (by omega); simp only [List.mem_cons, List.not_mem_nil, or_false,
      OfNat.zero_ne_ofNat, Nat.lt_irrefl, false_and, ↓reduceDIte] at h
    exact (congrArg (val ∘ T) (bpt_congr rfl (by omega))).trans (h.trans h60)
  · have h := hsw2 1 (by omega)
    have h1 : (1 : ℕ) ∉ ([2] : List ℕ) := by decide
    have h2 : ¬ (0 < 1 ∧ 1 - 1 ∈ ([2] : List ℕ)) := by decide
    rw [dite_eq_right h1, dite_eq_right h2] at h
    exact (congrArg (val ∘ T) (bpt_congr rfl (by omega))).trans (h.trans h61)
  · have h := hsw2 2 (by omega)
    have h1 : (2 : ℕ) ∈ ([2] : List ℕ) := by decide
    rw [dite_eq_left h1] at h
    exact (congrArg (val ∘ T) (bpt_congr rfl (by omega))).trans (h.trans h63)
  · have h := hsw2 3 (by omega)
    have h1 : (3 : ℕ) ∉ ([2] : List ℕ) := by decide
    have h2 : 0 < 3 ∧ 3 - 1 ∈ ([2] : List ℕ) := by decide
    rw [dite_eq_right h1, dite_eq_left h2] at h
    exact (congrArg (val ∘ T) (bpt_congr rfl (by omega))).trans (h.trans h62)
  · have h := hsw2 4 (by omega)
    have h1 : (4 : ℕ) ∉ ([2] : List ℕ) := by decide
    have h2 : ¬ (0 < 4 ∧ 4 - 1 ∈ ([2] : List ℕ)) := by decide
    rw [dite_eq_right h1, dite_eq_right h2] at h
    exact (congrArg (val ∘ T) (bpt_congr rfl (by omega))).trans (h.trans h64)
  · have h := hsw2 5 (by omega)
    have h1 : (5 : ℕ) ∉ ([2] : List ℕ) := by decide
    have h2 : ¬ (0 < 5 ∧ 5 - 1 ∈ ([2] : List ℕ)) := by decide
    rw [dite_eq_right h1, dite_eq_right h2] at h
    exact (congrArg (val ∘ T) (bpt_congr rfl (by omega))).trans (h.trans h65)

private def swapABTag (swapAB : Bool) (w : WTag) : WTag :=
  if swapAB then
    match w with | .alpha => .beta | .beta => .alpha | w => w
  else w

private lemma eval_halfBox {bp al be ga xL yL inV val}
    (he : BoxEvalAt (F := F) (n := n) bp al be ga xL yL inV val)
    (T : Fin (18 * 52) → Fin (18 * 52)) (c0 : ℕ) (hc0 : c0 + 18 < 52) (hc0p : 1 ≤ c0)
    (swapAB : Bool) (ux uy uxy wx wy wxy : MvPolynomial (Fin n ⊕ Fin n) F)
    (hu_xy : val (T (bpt 0 (c0 - 1) (by omega) (by omega))) = uxy)
    (hu_y : val (T (bpt 1 (c0 - 1) (by omega) (by omega))) = uy)
    (hu_x : val (T (bpt 2 (c0 - 1) (by omega) (by omega))) = ux)
    (hw_xy : val (T (bpt 9 (c0 - 1) (by omega) (by omega))) = wxy)
    (hw_y : val (T (bpt 10 (c0 - 1) (by omega) (by omega))) = wy)
    (hw_x : val (T (bpt 11 (c0 - 1) (by omega) (by omega))) = wx)
    (hspec : ∀ r c (hr : r < 12) (hc : c0 ≤ c ∧ c ≤ c0 + 18),
      match halfBoxSpec c0 hc0 hc0p r c with
      | some (.copy s) => bp (T (bpt r c (by omega) (by omega))) = .copy (T s)
      | some (.add s1 s2 w1 w2) =>
          bp (T (bpt r c (by omega) (by omega))) =
            .add (T s1) (T s2) (swapABTag swapAB w1) (swapABTag swapAB w2)
      | some (.mul s1 s2) => bp (T (bpt r c (by omega) (by omega))) = .mul (T s1) (T s2)
      | _ => True) :
    let al' := if swapAB then be else al
    let be' := if swapAB then al else be
    val (T (bpt 0 (c0 + 18) (by omega) (by omega))) =
      C al' * uxy + C be' * wxy + C ga * (ux * wy + uy * wx) ∧
    val (T (bpt 1 (c0 + 18) (by omega) (by omega))) = C al' * uy + C be' * wy ∧
    val (T (bpt 2 (c0 + 18) (by omega) (by omega))) = C al' * ux + C be' * wx ∧
    val (T (bpt 2 (c0 + 14) (by omega) (by omega))) = ux ∧
    val (T (bpt 3 (c0 + 15) (by omega) (by omega))) = wy ∧
    val (T (bpt 4 (c0 + 14) (by omega) (by omega))) = uy ∧
    val (T (bpt 5 (c0 + 15) (by omega) (by omega))) = wx := by
  dsimp only
  have hc_copy : ∀ r c (hr : r < 12) (hc : c0 ≤ c ∧ c ≤ c0 + 18) s,
      halfBoxSpec c0 hc0 hc0p r c = some (.copy s) →
      val (T (bpt r c (by omega) (by omega))) = val (T s) := by
    intro r c hr hc s hs
    have hm := hspec r c hr hc; rw [hs] at hm; exact eval_copy he hm
  have hc_add_one : ∀ r c (hr : r < 12) (hc : c0 ≤ c ∧ c ≤ c0 + 18) s1 s2 w1 w2,
      (w1 = .one ∨ w1 = .negOne) → (w2 = .one ∨ w2 = .negOne) →
      halfBoxSpec c0 hc0 hc0p r c = some (.add s1 s2 w1 w2) →
      bp (T (bpt r c (by omega) (by omega))) = .add (T s1) (T s2) w1 w2 := by
    intro r c hr hc s1 s2 w1 w2 hw1 hw2 hs
    have hm := hspec r c hr hc; rw [hs] at hm
    cases swapAB <;> rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;>
      simpa [swapABTag] using hm
  have hc_add_ab : ∀ r c (hr : r < 12) (hc : c0 ≤ c ∧ c ≤ c0 + 18) s1 s2,
      halfBoxSpec c0 hc0 hc0p r c = some (.add s1 s2 .alpha .beta) →
      val (T (bpt r c (by omega) (by omega))) =
        C (if swapAB then be else al) * val (T s1) +
          C (if swapAB then al else be) * val (T s2) := by
    intro r c hr hc s1 s2 hs
    have hm := hspec r c hr hc; rw [hs] at hm
    have hev := eval_add he hm
    cases swapAB <;> simpa [swapABTag] using hev
  have hc_mul : ∀ r c (hr : r < 12) (hc : c0 ≤ c ∧ c ≤ c0 + 18) s1 s2,
      halfBoxSpec c0 hc0 hc0p r c = some (.mul s1 s2) →
      val (T (bpt r c (by omega) (by omega))) = (C ga * val (T s1)) * val (T s2) := by
    intro r c hr hc s1 s2 hs
    have hm := hspec r c hr hc; rw [hs] at hm; exact eval_mul he hm
  have h00 : val (T (bpt 0 c0 (by omega) (by omega))) = uxy :=
    (hc_copy 0 c0 (by omega) (by omega) _ (by rw [halfBoxSpec_col0]; simp)).trans hu_xy
  have h01 : val (T (bpt 1 c0 (by omega) (by omega))) = uy :=
    (hc_copy 1 c0 (by omega) (by omega) _ (by rw [halfBoxSpec_col0]; simp)).trans hu_y
  have h02 : val (T (bpt 2 c0 (by omega) (by omega))) = ux :=
    (hc_copy 2 c0 (by omega) (by omega) _ (by rw [halfBoxSpec_col0]; simp)).trans hu_x
  have h09 : val (T (bpt 9 c0 (by omega) (by omega))) = wxy :=
    (hc_copy 9 c0 (by omega) (by omega) _ (by rw [halfBoxSpec_col0]; simp)).trans hw_xy
  have h010 : val (T (bpt 10 c0 (by omega) (by omega))) = wy :=
    (hc_copy 10 c0 (by omega) (by omega) _ (by rw [halfBoxSpec_col0]; simp)).trans hw_y
  have h011 : val (T (bpt 11 c0 (by omega) (by omega))) = wx :=
    (hc_copy 11 c0 (by omega) (by omega) _ (by rw [halfBoxSpec_col0]; simp)).trans hw_x
  have h08 : val (T (bpt 8 c0 (by omega) (by omega))) = wxy :=
    (hc_copy 8 c0 (by omega) (by omega) _ (by rw [halfBoxSpec_col0]; simp)).trans h09
  have h07 : val (T (bpt 7 c0 (by omega) (by omega))) = wxy :=
    (hc_copy 7 c0 (by omega) (by omega) _ (by rw [halfBoxSpec_col0]; simp)).trans h08
  have h06 : val (T (bpt 6 c0 (by omega) (by omega))) = wxy :=
    (hc_copy 6 c0 (by omega) (by omega) _ (by rw [halfBoxSpec_col0]; simp)).trans h07
  have h05 : val (T (bpt 5 c0 (by omega) (by omega))) = wxy :=
    (hc_copy 5 c0 (by omega) (by omega) _ (by rw [halfBoxSpec_col0]; simp)).trans h06
  have h10 : val (T (bpt 0 (c0 + 1) (by omega) (by omega))) = uxy :=
    (hc_copy 0 (c0 + 1) (by omega) (by omega) _ (by rw [halfBoxSpec_col1]; simp)).trans h00
  have h11 : val (T (bpt 1 (c0 + 1) (by omega) (by omega))) = uy :=
    (hc_copy 1 (c0 + 1) (by omega) (by omega) _ (by rw [halfBoxSpec_col1]; simp)).trans h01
  have h12 : val (T (bpt 2 (c0 + 1) (by omega) (by omega))) = ux :=
    (hc_copy 2 (c0 + 1) (by omega) (by omega) _ (by rw [halfBoxSpec_col1]; simp)).trans h02
  have h13 : val (T (bpt 3 (c0 + 1) (by omega) (by omega))) = ux :=
    (hc_copy 3 (c0 + 1) (by omega) (by omega) _ (by rw [halfBoxSpec_col1]; simp)).trans h02
  have h15 : val (T (bpt 5 (c0 + 1) (by omega) (by omega))) = wxy :=
    (hc_copy 5 (c0 + 1) (by omega) (by omega) _ (by rw [halfBoxSpec_col1]; simp)).trans h05
  have h110 : val (T (bpt 10 (c0 + 1) (by omega) (by omega))) = wy :=
    (hc_copy 10 (c0 + 1) (by omega) (by omega) _ (by rw [halfBoxSpec_col1]; simp)).trans h010
  have h111 : val (T (bpt 11 (c0 + 1) (by omega) (by omega))) = wx :=
    (hc_copy 11 (c0 + 1) (by omega) (by omega) _ (by rw [halfBoxSpec_col1]; simp)).trans h011
  have h19 : val (T (bpt 9 (c0 + 1) (by omega) (by omega))) = wy :=
    (hc_copy 9 (c0 + 1) (by omega) (by omega) _ (by rw [halfBoxSpec_col1]; simp)).trans h110
  have h18 : val (T (bpt 8 (c0 + 1) (by omega) (by omega))) = wy :=
    (hc_copy 8 (c0 + 1) (by omega) (by omega) _ (by rw [halfBoxSpec_col1]; simp)).trans h19
  have h17 : val (T (bpt 7 (c0 + 1) (by omega) (by omega))) = wy :=
    (hc_copy 7 (c0 + 1) (by omega) (by omega) _ (by rw [halfBoxSpec_col1]; simp)).trans h18
  have h16 : val (T (bpt 6 (c0 + 1) (by omega) (by omega))) = wy :=
    (hc_copy 6 (c0 + 1) (by omega) (by omega) _ (by rw [halfBoxSpec_col1]; simp)).trans h17
  have h20 : val (T (bpt 0 (c0 + 2) (by omega) (by omega))) = uxy :=
    (hc_copy 0 (c0 + 2) (by omega) (by omega) _ (by rw [halfBoxSpec_col2]; simp)).trans h10
  have h21 : val (T (bpt 1 (c0 + 2) (by omega) (by omega))) = uy :=
    (hc_copy 1 (c0 + 2) (by omega) (by omega) _ (by rw [halfBoxSpec_col2]; simp)).trans h11
  have h22 : val (T (bpt 2 (c0 + 2) (by omega) (by omega))) = uy :=
    (hc_copy 2 (c0 + 2) (by omega) (by omega) _ (by rw [halfBoxSpec_col2]; simp)).trans h11
  have h23 : val (T (bpt 3 (c0 + 2) (by omega) (by omega))) = ux :=
    (hc_copy 3 (c0 + 2) (by omega) (by omega) _ (by rw [halfBoxSpec_col2]; simp)).trans h12
  have h24 : val (T (bpt 4 (c0 + 2) (by omega) (by omega))) = ux :=
    (hc_copy 4 (c0 + 2) (by omega) (by omega) _ (by rw [halfBoxSpec_col2]; simp)).trans h13
  have h25 : val (T (bpt 5 (c0 + 2) (by omega) (by omega))) = wxy :=
    (hc_copy 5 (c0 + 2) (by omega) (by omega) _ (by rw [halfBoxSpec_col2]; simp)).trans h15
  have h26 : val (T (bpt 6 (c0 + 2) (by omega) (by omega))) = wy :=
    (hc_copy 6 (c0 + 2) (by omega) (by omega) _ (by rw [halfBoxSpec_col2]; simp)).trans h16
  have h27 : val (T (bpt 7 (c0 + 2) (by omega) (by omega))) = wy :=
    (hc_copy 7 (c0 + 2) (by omega) (by omega) _ (by rw [halfBoxSpec_col2]; simp)).trans h17
  have h211 : val (T (bpt 11 (c0 + 2) (by omega) (by omega))) = wx :=
    (hc_copy 11 (c0 + 2) (by omega) (by omega) _ (by rw [halfBoxSpec_col2]; simp)).trans h111
  have h210 : val (T (bpt 10 (c0 + 2) (by omega) (by omega))) = wx :=
    (hc_copy 10 (c0 + 2) (by omega) (by omega) _ (by rw [halfBoxSpec_col2]; simp)).trans h211
  have h29 : val (T (bpt 9 (c0 + 2) (by omega) (by omega))) = wx :=
    (hc_copy 9 (c0 + 2) (by omega) (by omega) _ (by rw [halfBoxSpec_col2]; simp)).trans h210
  have h28 : val (T (bpt 8 (c0 + 2) (by omega) (by omega))) = wx :=
    (hc_copy 8 (c0 + 2) (by omega) (by omega) _ (by rw [halfBoxSpec_col2]; simp)).trans h29
  have hmk_sw : ∀ (d : ℕ) (hd : d = 2 ∨ d = 5 ∨ d = 8 ∨ d = 11) (swaps : List ℕ)
      (hsw_eq : ∀ r c (hr : r < 10) (hc : c0 + d < c ∧ c ≤ c0 + d + 3),
        halfBoxSpec c0 hc0 hc0p r c =
          swapRoundSpec (c0 + d) 10 swaps r c (by omega) (by omega))
      (hdisj : ∀ r ∈ swaps, r + 1 < 10 ∧ (r + 1) ∉ swaps ∧ (r = 0 ∨ (r - 1) ∉ swaps)),
      ∀ r (hr : r < 10),
        val (T (bpt r (c0 + d + 3) (by omega) (by omega))) =
          if h : r ∈ swaps then
            val (T (bpt (r + 1) (c0 + d) (by have := (hdisj r h).1; omega) (by omega)))
          else if h' : 0 < r ∧ (r - 1) ∈ swaps then
            val (T (bpt (r - 1) (c0 + d) (by omega) (by omega)))
          else val (T (bpt r (c0 + d) (by omega) (by omega))) := by
    intro d hd swaps hsw_eq hdisj
    refine eval_swapRound he T (c0 + d) 10 swaps (by omega) (by omega) hdisj ?_
    intro r c hr hc
    have hEq := hsw_eq r c hr hc
    have hsb := swapRoundSpec_in_bounds (c0 + d) 10 swaps (by omega) (by omega) hr hc
    refine ⟨fun htop => ?_, fun htop hpos hbot => ?_, fun htop hno => ?_⟩
    · refine ⟨fun h => ?_, fun h hrt => ?_, fun h => ?_⟩
      · have hm := hspec r c (by omega) (by omega)
        rw [hEq, (hsb.1 htop).1 h] at hm; exact hm
      · exact hc_add_one r c (by omega) (by omega) _ _ _ _ (Or.inl rfl) (Or.inr rfl)
          (hEq.trans ((hsb.1 htop).2.1 h hrt))
      · have hm := hspec r c (by omega) (by omega)
        rw [hEq, (hsb.1 htop).2.2 h] at hm; exact hm
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · exact hc_add_one r c (by omega) (by omega) _ _ _ _ (Or.inl rfl) (Or.inl rfl)
          (hEq.trans ((hsb.2.1 htop hpos hbot).1 h))
      · have hm := hspec r c (by omega) (by omega)
        rw [hEq, (hsb.2.1 htop hpos hbot).2.1 h] at hm; exact hm
      · exact hc_add_one r c (by omega) (by omega) _ _ _ _ (Or.inl rfl) (Or.inr rfl)
          (hEq.trans ((hsb.2.1 htop hpos hbot).2.2 h))
    · have hm := hspec r c (by omega) (by omega)
      rw [hEq, hsb.2.2 htop hno] at hm; exact hm
  have hsw1 := hmk_sw 2 (Or.inl rfl) [2, 4]
    (fun _ _ _ hc => halfBoxSpec_swap1 c0 hc0 hc0p hc) (by decide)
  have hsw2 := hmk_sw 5 (Or.inr (Or.inl rfl)) [1, 3, 5, 7]
    (fun _ _ _ hc => halfBoxSpec_swap2 c0 hc0 hc0p hc) (by decide)
  have hsw3 := hmk_sw 8 (Or.inr (Or.inr (Or.inl rfl))) [2, 4, 6]
    (fun _ _ _ hc => halfBoxSpec_swap3 c0 hc0 hc0p hc) (by decide)
  have hsw4 := hmk_sw 11 (Or.inr (Or.inr (Or.inr rfl))) [1, 3, 5, 7]
    (fun _ _ _ hc => halfBoxSpec_swap4 c0 hc0 hc0p hc) (by decide)
  -- Helper to step one track through one swap round cleanly:
  have hstep : ∀ (d : ℕ) (hd : c0 + d + 3 < 52) (swaps : List ℕ)
      (hdisj : ∀ r ∈ swaps, r + 1 < 10 ∧ (r + 1) ∉ swaps ∧ (r = 0 ∨ (r - 1) ∉ swaps))
      (hsw : ∀ r (hr : r < 10),
        val (T (bpt r (c0 + d + 3) (by omega) (by omega))) =
          if h : r ∈ swaps then
            val (T (bpt (r + 1) (c0 + d) (by have := (hdisj r h).1; omega) (by omega)))
          else if h' : 0 < r ∧ (r - 1) ∈ swaps then
            val (T (bpt (r - 1) (c0 + d) (by omega) (by omega)))
          else val (T (bpt r (c0 + d) (by omega) (by omega))))
      (r rPrev : ℕ) (hr : r < 10) (hrP : rPrev < 10) (c1 c2 : ℕ)
      (hc1 : c1 = c0 + d + 3) (hc2 : c2 = c0 + d)
      (hmatchR : (r ∈ swaps ∧ rPrev = r + 1) ∨
        (r ∉ swaps ∧ 0 < r ∧ (r - 1) ∈ swaps ∧ rPrev = r - 1) ∨
        (r ∉ swaps ∧ ¬ (0 < r ∧ (r - 1) ∈ swaps) ∧ rPrev = r)),
      val (T (bpt r c1 (by omega) (by omega))) =
        val (T (bpt rPrev c2 (by omega) (by omega))) := by
    intro d hd swaps hdisj hsw r rPrev hr hrP c1 c2 hc1 hc2 hmatchR
    have h := hsw r hr
    have hb1 : bpt r c1 (by omega) (by omega) = bpt r (c0 + d + 3) (by omega) hd :=
      bpt_congr rfl hc1
    rw [hb1, h]
    rcases hmatchR with ⟨hm, hrp⟩ | ⟨hm, hpos, hbm, hrp⟩ | ⟨hm, hnb, hrp⟩
    · rw [dite_eq_left hm]; exact congrArg (fun x => val (T x)) (bpt_congr hrp.symm hc2.symm)
    · rw [dite_eq_right hm, dite_eq_left ⟨hpos, hbm⟩]
      exact congrArg (fun x => val (T x)) (bpt_congr hrp.symm hc2.symm)
    · rw [dite_eq_right hm, dite_eq_right hnb]
      exact congrArg (fun x => val (T x)) (bpt_congr hrp.symm hc2.symm)
  -- Trace the 10 tracks through the 4 rounds:
  have hs1 (r rP : ℕ) (hr : r < 10) (hrP : rP < 10)
      (h : (r ∈ ([2, 4] : List ℕ) ∧ rP = r + 1) ∨
        (r ∉ ([2, 4] : List ℕ) ∧ 0 < r ∧ (r - 1) ∈ ([2, 4] : List ℕ) ∧ rP = r - 1) ∨
        (r ∉ ([2, 4] : List ℕ) ∧ ¬ (0 < r ∧ (r - 1) ∈ ([2, 4] : List ℕ)) ∧ rP = r)) :
      val (T (bpt r (c0 + 5) (by omega) (by omega))) =
        val (T (bpt rP (c0 + 2) (by omega) (by omega))) :=
    hstep 2 (by omega) [2, 4] (by decide) hsw1 r rP hr hrP (c0 + 5) (c0 + 2) rfl rfl h
  have hs2 (r rP : ℕ) (hr : r < 10) (hrP : rP < 10)
      (h : (r ∈ ([1, 3, 5, 7] : List ℕ) ∧ rP = r + 1) ∨
        (r ∉ ([1, 3, 5, 7] : List ℕ) ∧ 0 < r ∧ (r - 1) ∈ ([1, 3, 5, 7] : List ℕ) ∧ rP = r - 1) ∨
        (r ∉ ([1, 3, 5, 7] : List ℕ) ∧ ¬ (0 < r ∧ (r - 1) ∈ ([1, 3, 5, 7] : List ℕ)) ∧ rP = r)) :
      val (T (bpt r (c0 + 8) (by omega) (by omega))) =
        val (T (bpt rP (c0 + 5) (by omega) (by omega))) :=
    hstep 5 (by omega) [1, 3, 5, 7] (by decide) hsw2 r rP hr hrP (c0 + 8) (c0 + 5) rfl rfl h
  have hs3 (r rP : ℕ) (hr : r < 10) (hrP : rP < 10)
      (h : (r ∈ ([2, 4, 6] : List ℕ) ∧ rP = r + 1) ∨
        (r ∉ ([2, 4, 6] : List ℕ) ∧ 0 < r ∧ (r - 1) ∈ ([2, 4, 6] : List ℕ) ∧ rP = r - 1) ∨
        (r ∉ ([2, 4, 6] : List ℕ) ∧ ¬ (0 < r ∧ (r - 1) ∈ ([2, 4, 6] : List ℕ)) ∧ rP = r)) :
      val (T (bpt r (c0 + 11) (by omega) (by omega))) =
        val (T (bpt rP (c0 + 8) (by omega) (by omega))) :=
    hstep 8 (by omega) [2, 4, 6] (by decide) hsw3 r rP hr hrP (c0 + 11) (c0 + 8) rfl rfl h
  have hs4 (r rP : ℕ) (hr : r < 10) (hrP : rP < 10)
      (h : (r ∈ ([1, 3, 5, 7] : List ℕ) ∧ rP = r + 1) ∨
        (r ∉ ([1, 3, 5, 7] : List ℕ) ∧ 0 < r ∧ (r - 1) ∈ ([1, 3, 5, 7] : List ℕ) ∧ rP = r - 1) ∨
        (r ∉ ([1, 3, 5, 7] : List ℕ) ∧ ¬ (0 < r ∧ (r - 1) ∈ ([1, 3, 5, 7] : List ℕ)) ∧ rP = r)) :
      val (T (bpt r (c0 + 14) (by omega) (by omega))) =
        val (T (bpt rP (c0 + 11) (by omega) (by omega))) :=
    hstep 11 (by omega) [1, 3, 5, 7] (by decide) hsw4 r rP hr hrP (c0 + 14) (c0 + 11) rfl rfl h
  have hf0 : val (T (bpt 0 (c0 + 14) (by omega) (by omega))) = uxy :=
    (hs4 0 0 (by omega) (by omega) (by decide)).trans
      ((hs3 0 0 (by omega) (by omega) (by decide)).trans
        ((hs2 0 0 (by omega) (by omega) (by decide)).trans
          ((hs1 0 0 (by omega) (by omega) (by decide)).trans h20)))
  have hf1 : val (T (bpt 1 (c0 + 14) (by omega) (by omega))) = wxy :=
    (hs4 1 2 (by omega) (by omega) (by decide)).trans
      ((hs3 2 3 (by omega) (by omega) (by decide)).trans
        ((hs2 3 4 (by omega) (by omega) (by decide)).trans
          ((hs1 4 5 (by omega) (by omega) (by decide)).trans h25)))
  have hf2 : val (T (bpt 2 (c0 + 14) (by omega) (by omega))) = ux :=
    (hs4 2 1 (by omega) (by omega) (by decide)).trans
      ((hs3 1 1 (by omega) (by omega) (by decide)).trans
        ((hs2 1 2 (by omega) (by omega) (by decide)).trans
          ((hs1 2 3 (by omega) (by omega) (by decide)).trans h23)))
  have hf3 : val (T (bpt 3 (c0 + 14) (by omega) (by omega))) = wy :=
    (hs4 3 4 (by omega) (by omega) (by decide)).trans
      ((hs3 4 5 (by omega) (by omega) (by decide)).trans
        ((hs2 5 6 (by omega) (by omega) (by decide)).trans
          ((hs1 6 6 (by omega) (by omega) (by decide)).trans h26)))
  have hf4 : val (T (bpt 4 (c0 + 14) (by omega) (by omega))) = uy :=
    (hs4 4 3 (by omega) (by omega) (by decide)).trans
      ((hs3 3 2 (by omega) (by omega) (by decide)).trans
        ((hs2 2 1 (by omega) (by omega) (by decide)).trans
          ((hs1 1 1 (by omega) (by omega) (by decide)).trans h21)))
  have hf5 : val (T (bpt 5 (c0 + 14) (by omega) (by omega))) = wx :=
    (hs4 5 6 (by omega) (by omega) (by decide)).trans
      ((hs3 6 7 (by omega) (by omega) (by decide)).trans
        ((hs2 7 8 (by omega) (by omega) (by decide)).trans
          ((hs1 8 8 (by omega) (by omega) (by decide)).trans h28)))
  have hf6 : val (T (bpt 6 (c0 + 14) (by omega) (by omega))) = uy :=
    (hs4 6 5 (by omega) (by omega) (by decide)).trans
      ((hs3 5 4 (by omega) (by omega) (by decide)).trans
        ((hs2 4 3 (by omega) (by omega) (by decide)).trans
          ((hs1 3 2 (by omega) (by omega) (by decide)).trans h22)))
  have hf7 : val (T (bpt 7 (c0 + 14) (by omega) (by omega))) = wy :=
    (hs4 7 8 (by omega) (by omega) (by decide)).trans
      ((hs3 8 8 (by omega) (by omega) (by decide)).trans
        ((hs2 8 7 (by omega) (by omega) (by decide)).trans
          ((hs1 7 7 (by omega) (by omega) (by decide)).trans h27)))
  have hf8 : val (T (bpt 8 (c0 + 14) (by omega) (by omega))) = ux :=
    (hs4 8 7 (by omega) (by omega) (by decide)).trans
      ((hs3 7 6 (by omega) (by omega) (by decide)).trans
        ((hs2 6 5 (by omega) (by omega) (by decide)).trans
          ((hs1 5 4 (by omega) (by omega) (by decide)).trans h24)))
  have hf9 : val (T (bpt 9 (c0 + 14) (by omega) (by omega))) = wx :=
    (hs4 9 9 (by omega) (by omega) (by decide)).trans
      ((hs3 9 9 (by omega) (by omega) (by decide)).trans
        ((hs2 9 9 (by omega) (by omega) (by decide)).trans
          ((hs1 9 9 (by omega) (by omega) (by decide)).trans h29)))
  have h15_1 : val (T (bpt 1 (c0 + 15) (by omega) (by omega))) = wxy :=
    (hc_copy 1 (c0 + 15) (by omega) (by omega) _ (by rw [halfBoxSpec_col15]; simp)).trans hf1
  have h15_3 : val (T (bpt 3 (c0 + 15) (by omega) (by omega))) = wy :=
    (hc_copy 3 (c0 + 15) (by omega) (by omega) _ (by rw [halfBoxSpec_col15]; simp)).trans hf3
  have h15_5 : val (T (bpt 5 (c0 + 15) (by omega) (by omega))) = wx :=
    (hc_copy 5 (c0 + 15) (by omega) (by omega) _ (by rw [halfBoxSpec_col15]; simp)).trans hf5
  have h15_7 : val (T (bpt 7 (c0 + 15) (by omega) (by omega))) = wy :=
    (hc_copy 7 (c0 + 15) (by omega) (by omega) _ (by rw [halfBoxSpec_col15]; simp)).trans hf7
  have h15_9 : val (T (bpt 9 (c0 + 15) (by omega) (by omega))) = wx :=
    (hc_copy 9 (c0 + 15) (by omega) (by omega) _ (by rw [halfBoxSpec_col15]; simp)).trans hf9
  have h15_0 : val (T (bpt 0 (c0 + 15) (by omega) (by omega))) =
      C (if swapAB then be else al) * uxy + C (if swapAB then al else be) * wxy := by
    rw [hc_add_ab 0 (c0 + 15) (by omega) (by omega)
      (bpt 0 (c0 + 14) (by omega) (by omega)) (bpt 1 (c0 + 15) (by omega) (by omega))
      (by rw [halfBoxSpec_col15]; simp), hf0, h15_1]
  have h15_2 : val (T (bpt 2 (c0 + 15) (by omega) (by omega))) = C ga * ux * wy := by
    rw [hc_mul 2 (c0 + 15) (by omega) (by omega)
      (bpt 2 (c0 + 14) (by omega) (by omega)) (bpt 3 (c0 + 15) (by omega) (by omega))
      (by rw [halfBoxSpec_col15]; simp), hf2, h15_3]
  have h15_4 : val (T (bpt 4 (c0 + 15) (by omega) (by omega))) = C ga * uy * wx := by
    rw [hc_mul 4 (c0 + 15) (by omega) (by omega)
      (bpt 4 (c0 + 14) (by omega) (by omega)) (bpt 5 (c0 + 15) (by omega) (by omega))
      (by rw [halfBoxSpec_col15]; simp), hf4, h15_5]
  have h15_6 : val (T (bpt 6 (c0 + 15) (by omega) (by omega))) =
      C (if swapAB then be else al) * uy + C (if swapAB then al else be) * wy := by
    rw [hc_add_ab 6 (c0 + 15) (by omega) (by omega)
      (bpt 6 (c0 + 14) (by omega) (by omega)) (bpt 7 (c0 + 15) (by omega) (by omega))
      (by rw [halfBoxSpec_col15]; simp), hf6, h15_7]
  have h15_8 : val (T (bpt 8 (c0 + 15) (by omega) (by omega))) =
      C (if swapAB then be else al) * ux + C (if swapAB then al else be) * wx := by
    rw [hc_add_ab 8 (c0 + 15) (by omega) (by omega)
      (bpt 8 (c0 + 14) (by omega) (by omega)) (bpt 9 (c0 + 15) (by omega) (by omega))
      (by rw [halfBoxSpec_col15]; simp), hf8, h15_9]
  have h16_4 : val (T (bpt 4 (c0 + 16) (by omega) (by omega))) = C ga * uy * wx :=
    (hc_copy 4 (c0 + 16) (by omega) (by omega) _ (by rw [halfBoxSpec_col16]; simp)).trans h15_4
  have h16_3 : val (T (bpt 3 (c0 + 16) (by omega) (by omega))) = C ga * uy * wx :=
    (hc_copy 3 (c0 + 16) (by omega) (by omega) _ (by rw [halfBoxSpec_col16]; simp)).trans h16_4
  have h16_2 : val (T (bpt 2 (c0 + 16) (by omega) (by omega))) =
      C ga * ux * wy + C ga * uy * wx := by
    have hm := hc_add_one 2 (c0 + 16) (by omega) (by omega)
      (bpt 2 (c0 + 15) (by omega) (by omega)) (bpt 3 (c0 + 16) (by omega) (by omega))
      .one .one (Or.inl rfl) (Or.inl rfl) (by rw [halfBoxSpec_col16]; simp)
    rw [eval_add he hm, h15_2, h16_3]; simp
  have h16_1 : val (T (bpt 1 (c0 + 16) (by omega) (by omega))) =
      C ga * ux * wy + C ga * uy * wx :=
    (hc_copy 1 (c0 + 16) (by omega) (by omega) _ (by rw [halfBoxSpec_col16]; simp)).trans h16_2
  have h16_0 : val (T (bpt 0 (c0 + 16) (by omega) (by omega))) =
      C (if swapAB then be else al) * uxy + C (if swapAB then al else be) * wxy +
        C ga * (ux * wy + uy * wx) := by
    have hm := hc_add_one 0 (c0 + 16) (by omega) (by omega)
      (bpt 0 (c0 + 15) (by omega) (by omega)) (bpt 1 (c0 + 16) (by omega) (by omega))
      .one .one (Or.inl rfl) (Or.inl rfl) (by rw [halfBoxSpec_col16]; simp)
    rw [eval_add he hm, h15_0, h16_1]; simp; ring
  have h16_6 : val (T (bpt 6 (c0 + 16) (by omega) (by omega))) =
      C (if swapAB then be else al) * uy + C (if swapAB then al else be) * wy :=
    (hc_copy 6 (c0 + 16) (by omega) (by omega) _ (by rw [halfBoxSpec_col16]; simp)).trans h15_6
  have h16_8 : val (T (bpt 8 (c0 + 16) (by omega) (by omega))) =
      C (if swapAB then be else al) * ux + C (if swapAB then al else be) * wx :=
    (hc_copy 8 (c0 + 16) (by omega) (by omega) _ (by rw [halfBoxSpec_col16]; simp)).trans h15_8
  have h17_0 : val (T (bpt 0 (c0 + 17) (by omega) (by omega))) =
      C (if swapAB then be else al) * uxy + C (if swapAB then al else be) * wxy +
        C ga * (ux * wy + uy * wx) :=
    (hc_copy 0 (c0 + 17) (by omega) (by omega) _ (by rw [halfBoxSpec_col17]; simp)).trans h16_0
  have h17_6 : val (T (bpt 6 (c0 + 17) (by omega) (by omega))) =
      C (if swapAB then be else al) * uy + C (if swapAB then al else be) * wy :=
    (hc_copy 6 (c0 + 17) (by omega) (by omega) _ (by rw [halfBoxSpec_col17]; simp)).trans h16_6
  have h17_1 : val (T (bpt 1 (c0 + 17) (by omega) (by omega))) =
      C (if swapAB then be else al) * uy + C (if swapAB then al else be) * wy := by
    have h5 := (hc_copy 5 (c0 + 17) (by omega) (by omega) _
      (by rw [halfBoxSpec_col17]; simp)).trans h17_6
    have h4 := (hc_copy 4 (c0 + 17) (by omega) (by omega) _
      (by rw [halfBoxSpec_col17]; simp)).trans h5
    have h3 := (hc_copy 3 (c0 + 17) (by omega) (by omega) _
      (by rw [halfBoxSpec_col17]; simp)).trans h4
    have h2 := (hc_copy 2 (c0 + 17) (by omega) (by omega) _
      (by rw [halfBoxSpec_col17]; simp)).trans h3
    exact (hc_copy 1 (c0 + 17) (by omega) (by omega) _
      (by rw [halfBoxSpec_col17]; simp)).trans h2
  have h17_8 : val (T (bpt 8 (c0 + 17) (by omega) (by omega))) =
      C (if swapAB then be else al) * ux + C (if swapAB then al else be) * wx :=
    (hc_copy 8 (c0 + 17) (by omega) (by omega) _ (by rw [halfBoxSpec_col17]; simp)).trans h16_8
  have h18_0 : val (T (bpt 0 (c0 + 18) (by omega) (by omega))) =
      C (if swapAB then be else al) * uxy + C (if swapAB then al else be) * wxy +
        C ga * (ux * wy + uy * wx) :=
    (hc_copy 0 (c0 + 18) (by omega) (by omega) _ (by rw [halfBoxSpec_col18]; simp)).trans h17_0
  have h18_1 : val (T (bpt 1 (c0 + 18) (by omega) (by omega))) =
      C (if swapAB then be else al) * uy + C (if swapAB then al else be) * wy :=
    (hc_copy 1 (c0 + 18) (by omega) (by omega) _ (by rw [halfBoxSpec_col18]; simp)).trans h17_1
  have h18_8 : val (T (bpt 8 (c0 + 18) (by omega) (by omega))) =
      C (if swapAB then be else al) * ux + C (if swapAB then al else be) * wx :=
    (hc_copy 8 (c0 + 18) (by omega) (by omega) _ (by rw [halfBoxSpec_col18]; simp)).trans h17_8
  have h18_2 : val (T (bpt 2 (c0 + 18) (by omega) (by omega))) =
      C (if swapAB then be else al) * ux + C (if swapAB then al else be) * wx := by
    have h7 := (hc_copy 7 (c0 + 18) (by omega) (by omega) _
      (by rw [halfBoxSpec_col18]; simp)).trans h18_8
    have h6 := (hc_copy 6 (c0 + 18) (by omega) (by omega) _
      (by rw [halfBoxSpec_col18]; simp)).trans h7
    have h5 := (hc_copy 5 (c0 + 18) (by omega) (by omega) _
      (by rw [halfBoxSpec_col18]; simp)).trans h6
    have h4 := (hc_copy 4 (c0 + 18) (by omega) (by omega) _
      (by rw [halfBoxSpec_col18]; simp)).trans h5
    have h3 := (hc_copy 3 (c0 + 18) (by omega) (by omega) _
      (by rw [halfBoxSpec_col18]; simp)).trans h4
    exact (hc_copy 2 (c0 + 18) (by omega) (by omega) _
      (by rw [halfBoxSpec_col18]; simp)).trans h3
  exact ⟨h18_0, h18_1, h18_2, hf2, h15_3, hf4, h15_5⟩

private lemma eval_outTail {bp al be ga xL yL inV val}
    (he : BoxEvalAt (F := F) (n := n) bp al be ga xL yL inV val)
    (vx vy vxy : MvPolynomial (Fin n ⊕ Fin n) F)
    (h0 : val (bpt 0 40) = vxy) (h1 : val (bpt 1 40) = vy) (h2 : val (bpt 2 40) = vx)
    (hmatch : ∀ r c (hr : r < 18) (hc : c < 52),
      outTailSpec r c ≠ none → bp (bpt r c hr hc) = (outTailSpec r c).getD .empty) :
    val (portPt 1 0) = vx ∧ val (portPt 1 1) = vy ∧ val (portPt 1 2) = vxy ∧
    val (portPt 0 0) = vx ∧ val (portPt 0 1) = vy ∧ val (portPt 0 2) = vxy := by
  have hfk := eval_fork3 he id 40 (by omega) vxy vy vx h0 h1 h2 ?_
  · have hcp : ∀ r c (hr : r < 18) (hc : c < 52) s,
        outTailSpec r c = some (.copy s) → val (bpt r c hr hc) = val s := fun r c hr hc s hs => by
      have hm := hmatch r c hr hc (by simp [hs]); rw [hs] at hm; exact eval_copy he hm
    have hE0 : val (portPt 1 0) = vx :=
      (hcp 2 51 (by omega) (by omega) (bpt 2 50) rfl).trans
        ((hcp 2 50 (by omega) (by omega) (bpt 2 49) rfl).trans hfk.2.2.1)
    have hE1 : val (portPt 1 1) = vy :=
      (hcp 1 51 (by omega) (by omega) (bpt 1 50) rfl).trans
        ((hcp 1 50 (by omega) (by omega) (bpt 1 49) rfl).trans hfk.2.1)
    have hE2 : val (portPt 1 2) = vxy :=
      (hcp 0 51 (by omega) (by omega) (bpt 0 50) rfl).trans
        ((hcp 0 50 (by omega) (by omega) (bpt 0 49) rfl).trans hfk.1)
    have hS0 : val (portPt 0 0) = vx := by
      have hdn : ∀ k (hk : k ≤ 10), val (bpt (5 + k) 49 (by omega) (by omega)) = vx := by
        intro k; induction k with
        | zero => intro _; exact hfk.2.2.2.2.2
        | succ k ih =>
          intro hk
          have hs : outTailSpec (5 + (k + 1)) 49 =
              some (.copy (bpt (5 + k) 49 (by omega) (by omega))) :=
            (outTailSpec_col49 (by omega)).trans
              (congrArg (some ∘ CellSpec.copy) (bpt_congr (by omega) rfl))
          exact (hcp _ _ _ _ _ hs).trans (ih (by omega))
      have hlt : ∀ k (hk : k ≤ 19), val (bpt 15 (49 - k) (by omega) (by omega)) = vx := by
        intro k; induction k with
        | zero => intro _; exact hdn 10 le_rfl
        | succ k ih =>
          intro hk
          have hs : outTailSpec 15 (49 - (k + 1)) =
              some (.copy (bpt 15 (49 - k) (by omega) (by omega))) :=
            (outTailSpec_row15 (by omega)).trans
              (congrArg (some ∘ CellSpec.copy) (bpt_congr rfl (by omega)))
          exact (hcp _ _ _ _ _ hs).trans (ih (by omega))
      exact (hcp 17 30 (by omega) (by omega) (bpt 16 30) rfl).trans
        ((hcp 16 30 (by omega) (by omega) (bpt 15 30) rfl).trans (hlt 19 le_rfl))
    have hS1 : val (portPt 0 1) = vy := by
      have h450 := (hcp 4 50 (by omega) (by omega) (bpt 4 49) rfl).trans hfk.2.2.2.2.1
      have hdn : ∀ k (hk : k ≤ 12), val (bpt (4 + k) 50 (by omega) (by omega)) = vy := by
        intro k; induction k with
        | zero => intro _; exact h450
        | succ k ih =>
          intro hk
          have hs : outTailSpec (4 + (k + 1)) 50 =
              some (.copy (bpt (4 + k) 50 (by omega) (by omega))) :=
            (outTailSpec_col50 (by omega)).trans
              (congrArg (some ∘ CellSpec.copy) (bpt_congr (by omega) rfl))
          exact (hcp _ _ _ _ _ hs).trans (ih (by omega))
      have hlt : ∀ k (hk : k ≤ 19), val (bpt 16 (50 - k) (by omega) (by omega)) = vy := by
        intro k; induction k with
        | zero => intro _; exact hdn 12 le_rfl
        | succ k ih =>
          intro hk
          have hs : outTailSpec 16 (50 - (k + 1)) =
              some (.copy (bpt 16 (50 - k) (by omega) (by omega))) :=
            (outTailSpec_row16 (by omega)).trans
              (congrArg (some ∘ CellSpec.copy) (bpt_congr rfl (by omega)))
          exact (hcp _ _ _ _ _ hs).trans (ih (by omega))
      exact (hcp 17 31 (by omega) (by omega) (bpt 16 31) rfl).trans (hlt 19 le_rfl)
    have hS2 : val (portPt 0 2) = vxy := by
      have h351 := (hcp 3 51 (by omega) (by omega) (bpt 3 50) rfl).trans
        ((hcp 3 50 (by omega) (by omega) (bpt 3 49) rfl).trans hfk.2.2.2.1)
      have hdn : ∀ k (hk : k ≤ 14), val (bpt (3 + k) 51 (by omega) (by omega)) = vxy := by
        intro k; induction k with
        | zero => intro _; exact h351
        | succ k ih =>
          intro hk
          have hs : outTailSpec (3 + (k + 1)) 51 =
              some (.copy (bpt (3 + k) 51 (by omega) (by omega))) :=
            (outTailSpec_col51 (by omega)).trans
              (congrArg (some ∘ CellSpec.copy) (bpt_congr (by omega) rfl))
          exact (hcp _ _ _ _ _ hs).trans (ih (by omega))
      have hlt : ∀ k (hk : k ≤ 19), val (bpt 17 (51 - k) (by omega) (by omega)) = vxy := by
        intro k; induction k with
        | zero => intro _; exact hdn 14 le_rfl
        | succ k ih =>
          intro hk
          have hs : outTailSpec 17 (51 - (k + 1)) =
              some (.copy (bpt 17 (51 - k) (by omega) (by omega))) :=
            (outTailSpec_row17 (by omega)).trans
              (congrArg (some ∘ CellSpec.copy) (bpt_congr rfl (by omega)))
          exact (hcp _ _ _ _ _ hs).trans (ih (by omega))
      exact hlt 19 le_rfl
    exact ⟨hE0, hE1, hE2, hS0, hS1, hS2⟩
  · intro r c hr hc
    cases hfk : fork3Spec 40 (by omega) r c with
    | none => trivial
    | some cs =>
      have hot : outTailSpec r c = some cs := outTailSpec_of_fork3 hfk
      have hm := hmatch r c (by omega) (by omega) (by simp [hot])
      rw [hot] at hm
      cases cs with
      | copy _ => exact hm
      | add _ _ _ _ => exact hm
      | _ => trivial

/-- Complete symbolic verification of `bpA` (`N = IN₁`, `W = IN₂`, `E = OUT₁`, `S = OUT₂`). -/
lemma eval_bpA {al be ga xL yL inV val}
    (he : BoxEvalAt (F := F) (n := n) bpA al be ga xL yL inV val) :
    let uxy := inV 2 0; let uy := inV 2 1; let ux := inV 2 2
    let wxy := inV 3 0; let wy := inV 3 1; let wx := inV 3 2
    let vx := C al * ux + C be * wx
    let vy := C al * uy + C be * wy
    let vxy := C al * uxy + C be * wxy + C ga * (ux * wy + uy * wx)
    val (portPt 1 0) = vx ∧ val (portPt 1 1) = vy ∧ val (portPt 1 2) = vxy ∧
    val (portPt 0 0) = vx ∧ val (portPt 0 1) = vy ∧ val (portPt 0 2) = vxy ∧
    val (bpt 2 36) = ux ∧ val (bpt 3 37) = wy ∧
    val (bpt 4 36) = uy ∧ val (bpt 5 37) = wx := by
  dsimp only
  have hn0 : val (bpt 0 21) = inV 2 0 := by
    have := he (bpt 0 21); rwa [show bpA (bpt 0 21) = .extIn 2 0 from rfl] at this
  have hn1 : val (bpt 1 21) = inV 2 1 := by
    have a0 : val (bpt 0 20) = inV 2 1 := by
      have := he (bpt 0 20); rwa [show bpA (bpt 0 20) = .extIn 2 1 from rfl] at this
    exact (eval_copy he (p := bpt 1 21) (s := bpt 1 20) rfl).trans
      ((eval_copy he (p := bpt 1 20) (s := bpt 0 20) rfl).trans a0)
  have hn2 : val (bpt 2 21) = inV 2 2 := by
    have a0 : val (bpt 0 19) = inV 2 2 := by
      have := he (bpt 0 19); rwa [show bpA (bpt 0 19) = .extIn 2 2 from rfl] at this
    exact (eval_copy he (p := bpt 2 21) (s := bpt 2 20) rfl).trans
      ((eval_copy he (p := bpt 2 20) (s := bpt 2 19) rfl).trans
        ((eval_copy he (p := bpt 2 19) (s := bpt 1 19) rfl).trans
          ((eval_copy he (p := bpt 1 19) (s := bpt 0 19) rfl).trans a0)))
  have hcpA : ∀ r c (hr : r < 18) (hc : c ≤ 21) s,
      wInASpec r c = some (.copy s) → nInSpec r c = none →
      val (bpt r c hr (by omega)) = val s := fun r c hr hc s hw hn => by
    have hbp : bpA (bpt r c hr (by omega)) = .copy s := by
      rw [bpA_of_col_le hr hc, hn, orElse_none_left, hw]; rfl
    exact eval_copy he hbp
  have hw0 : val (bpt 9 21) = inV 3 0 := by
    have a0 : val (bpt 15 0) = inV 3 0 := by
      have := he (bpt 15 0); rwa [show bpA (bpt 15 0) = .extIn 3 0 from rfl] at this
    have hup : ∀ k (hk : k ≤ 6), val (bpt (15 - k) 0 (by omega) (by omega)) = inV 3 0 := by
      intro k; induction k with
      | zero => intro _; exact a0
      | succ k ih =>
        intro hk
        refine (hcpA (15 - (k + 1)) 0 (by omega) (by omega)
          (bpt (15 - k) 0 (by omega) (by omega)) ?_
          (nInSpec_none_of_not_box (by omega))).trans (ih (by omega))
        exact (wInASpec_col0 (by omega)).trans
          (congrArg (some ∘ CellSpec.copy) (bpt_congr (by omega) rfl))
    have hrt : ∀ c (hc : c ≤ 21), val (bpt 9 c (by omega) (by omega)) = inV 3 0 := by
      intro c; induction c with
      | zero => intro _; exact hup 6 le_rfl
      | succ c ih =>
        intro hc
        refine (hcpA 9 (c + 1) (by omega) hc (bpt 9 c (by omega) (by omega))
          ?_ (nInSpec_none_of_not_box (by omega))).trans (ih (by omega))
        exact (wInASpec_row9 (by omega)).trans
          (congrArg (some ∘ CellSpec.copy) (bpt_congr rfl (by omega)))
    exact hrt 21 le_rfl
  have hw1 : val (bpt 10 21) = inV 3 1 := by
    have a0 : val (bpt 16 0) = inV 3 1 := by
      have := he (bpt 16 0); rwa [show bpA (bpt 16 0) = .extIn 3 1 from rfl] at this
    have a1 := (eval_copy he (p := bpt 16 1) (s := bpt 16 0) rfl).trans a0
    have hup : ∀ k (hk : k ≤ 6), val (bpt (16 - k) 1 (by omega) (by omega)) = inV 3 1 := by
      intro k; induction k with
      | zero => intro _; exact a1
      | succ k ih =>
        intro hk
        refine (hcpA (16 - (k + 1)) 1 (by omega) (by omega)
          (bpt (16 - k) 1 (by omega) (by omega)) ?_
          (nInSpec_none_of_not_box (by omega))).trans (ih (by omega))
        exact (wInASpec_col1 (by omega)).trans
          (congrArg (some ∘ CellSpec.copy) (bpt_congr (by omega) rfl))
    have hrt : ∀ k (hk : k ≤ 20), val (bpt 10 (1 + k) (by omega) (by omega)) = inV 3 1 := by
      intro k; induction k with
      | zero => intro _; exact hup 6 le_rfl
      | succ k ih =>
        intro hk
        refine (hcpA 10 (1 + (k + 1)) (by omega) (by omega)
          (bpt 10 (1 + k) (by omega) (by omega)) ?_
          (nInSpec_none_of_not_box (by omega))).trans (ih (by omega))
        exact (wInASpec_row10 (by omega)).trans
          (congrArg (some ∘ CellSpec.copy) (bpt_congr rfl (by omega)))
    exact hrt 20 le_rfl
  have hw2 : val (bpt 11 21) = inV 3 2 := by
    have a0 : val (bpt 17 0) = inV 3 2 := by
      have := he (bpt 17 0); rwa [show bpA (bpt 17 0) = .extIn 3 2 from rfl] at this
    have a1 := (eval_copy he (p := bpt 17 1) (s := bpt 17 0) rfl).trans a0
    have a2 := (eval_copy he (p := bpt 17 2) (s := bpt 17 1) rfl).trans a1
    have hup : ∀ k (hk : k ≤ 6), val (bpt (17 - k) 2 (by omega) (by omega)) = inV 3 2 := by
      intro k; induction k with
      | zero => intro _; exact a2
      | succ k ih =>
        intro hk
        refine (hcpA (17 - (k + 1)) 2 (by omega) (by omega)
          (bpt (17 - k) 2 (by omega) (by omega)) ?_
          (nInSpec_none_of_not_box (by omega))).trans (ih (by omega))
        exact (wInASpec_col2 (by omega)).trans
          (congrArg (some ∘ CellSpec.copy) (bpt_congr (by omega) rfl))
    have hrt : ∀ k (hk : k ≤ 19), val (bpt 11 (2 + k) (by omega) (by omega)) = inV 3 2 := by
      intro k; induction k with
      | zero => intro _; exact hup 6 le_rfl
      | succ k ih =>
        intro hk
        refine (hcpA 11 (2 + (k + 1)) (by omega) (by omega)
          (bpt 11 (2 + k) (by omega) (by omega)) ?_
          (nInSpec_none_of_not_box (by omega))).trans (ih (by omega))
        exact (wInASpec_row11 (by omega)).trans
          (congrArg (some ∘ CellSpec.copy) (bpt_congr rfl (by omega)))
    exact hrt 19 le_rfl
  have hhb := eval_halfBox he id 22 (by omega) (by omega) false
    (inV 2 2) (inV 2 1) (inV 2 0) (inV 3 2) (inV 3 1) (inV 3 0)
    hn0 hn1 hn2 hw0 hw1 hw2
    (fun r c hr hc => by
      have hbp : bpA (bpt r c (by omega) (by omega)) =
          (halfBoxSpec 22 (by omega) (by omega) r c).getD .empty :=
        bpA_of_mid (by omega) hc
      cases h : halfBoxSpec 22 (by omega) (by omega) r c with
      | none => trivial
      | some cs =>
        rw [h] at hbp
        cases cs with
        | copy _ => exact hbp
        | add _ _ _ _ => exact hbp
        | mul _ _ => exact hbp
        | _ => trivial)
  have hot := eval_outTail he _ _ _ hhb.1 hhb.2.1 hhb.2.2.1 fun r c hr hc hne => by
    have hdisj : ¬ (c ≤ 21) ∧ ¬ (c ≤ 40 ∧ r ≤ 11) :=
      ⟨fun h => hne (outTailSpec_none_of_left (Or.inl h)),
        fun h => hne (outTailSpec_none_of_left (Or.inr h))⟩
    exact bpA_of_tail hr hc hdisj.1 hdisj.2
  exact ⟨hot.1, hot.2.1, hot.2.2.1, hot.2.2.2.1, hot.2.2.2.2.1, hot.2.2.2.2.2,
    hhb.2.2.2.1, hhb.2.2.2.2.1, hhb.2.2.2.2.2.1, hhb.2.2.2.2.2.2⟩

/-- Complete symbolic verification of `bpL` (`Leaf` box for `.var` / `.const`). -/
lemma eval_bpL {isX isY : Bool} {al be ga xL yL inV val}
    (he : BoxEvalAt (F := F) (n := n) (bpL isX isY) al be ga xL yL inV val) :
    let vx := if isX then xL else 0
    let vy := if isY then yL else 0
    val (portPt 1 0) = vx ∧ val (portPt 1 1) = vy ∧ val (portPt 1 2) = 0 ∧
    val (portPt 0 0) = vx ∧ val (portPt 0 1) = vy ∧ val (portPt 0 2) = 0 := by
  dsimp only
  have h0 : val (bpt 0 40) = 0 := by
    have := he (bpt 0 40); rwa [show bpL isX isY (bpt 0 40) = .empty from rfl] at this
  have h1 : val (bpt 1 40) = if isY then yL else 0 := by
    have := he (bpt 1 40)
    cases isY
    · rwa [show bpL isX false (bpt 1 40) = .empty from rfl] at this
    · rwa [show bpL isX true (bpt 1 40) = .leafY from rfl] at this
  have h2 : val (bpt 2 40) = if isX then xL else 0 := by
    have := he (bpt 2 40)
    cases isX
    · rwa [show bpL false isY (bpt 2 40) = .empty from rfl] at this
    · rwa [show bpL true isY (bpt 2 40) = .leafX from rfl] at this
  refine eval_outTail he _ _ _ h0 h1 h2 fun r c hr hc hne => ?_
  have hnot240 : ¬ (r = 2 ∧ c = 40) := by rintro ⟨rfl, rfl⟩; exact hne rfl
  have hnot140 : ¬ (r = 1 ∧ c = 40) := by rintro ⟨rfl, rfl⟩; exact hne rfl
  exact bpL_of_ne isX isY hr hc hnot240 hnot140

private lemma eval_nSplit_generic {al be ga xL yL inV val}
    (he : BoxEvalAt (F := F) (n := n) bpB al be ga xL yL inV val)
    (T : Fin (18 * 52) → Fin (18 * 52)) (portIn : Fin 4)
    (hmatch : ∀ r c (hr : r ≤ 8) (hc : 19 ≤ c ∧ c ≤ 32),
      match nSplitSpec r c with
      | some (.extIn 2 j) => bpB (T (bpt r c (by omega) (by omega))) = .extIn portIn j
      | some (.copy s) => bpB (T (bpt r c (by omega) (by omega))) = .copy (T s)
      | some (.add s1 s2 w1 w2) =>
          (w1 = .one ∨ w1 = .negOne) → (w2 = .one ∨ w2 = .negOne) →
          bpB (T (bpt r c (by omega) (by omega))) = .add (T s1) (T s2) w1 w2
      | _ => True) :
    val (T (bpt 0 32)) = inV portIn 0 ∧
    val (T (bpt 1 32)) = inV portIn 1 ∧
    val (T (bpt 2 32)) = inV portIn 2 ∧
    val (T (bpt 6 19)) = inV portIn 2 ∧
    val (T (bpt 7 19)) = inV portIn 1 ∧
    val (T (bpt 8 19)) = inV portIn 0 := by
  have hcp : ∀ r c (hr : r ≤ 8) (hc : 19 ≤ c ∧ c ≤ 32) s,
      nSplitSpec r c = some (.copy s) →
      val (T (bpt r c (by omega) (by omega))) = val (T s) := fun r c hr hc s hs => by
    have hm := hmatch r c hr hc; rw [hs] at hm; exact eval_copy he hm
  have hin : ∀ r c (hr : r ≤ 8) (hc : 19 ≤ c ∧ c ≤ 32) j,
      nSplitSpec r c = some (.extIn 2 j) →
      val (T (bpt r c (by omega) (by omega))) = inV portIn j := fun r c hr hc j hj => by
    have hm := hmatch r c hr hc; rw [hj] at hm
    have hv := he (T (bpt r c (by omega) (by omega))); rwa [hm] at hv
  have h0_21 : val (T (bpt 0 21)) = inV portIn 0 :=
    hin 0 21 (by omega) (by omega) 0 rfl
  have h1_21 : val (T (bpt 1 21)) = inV portIn 1 :=
    (hcp 1 21 (by omega) (by omega) (bpt 1 20) rfl).trans
      ((hcp 1 20 (by omega) (by omega) (bpt 0 20) rfl).trans
        (hin 0 20 (by omega) (by omega) 1 rfl))
  have h2_21 : val (T (bpt 2 21)) = inV portIn 2 :=
    (hcp 2 21 (by omega) (by omega) (bpt 2 20) rfl).trans
      ((hcp 2 20 (by omega) (by omega) (bpt 2 19) rfl).trans
        ((hcp 2 19 (by omega) (by omega) (bpt 1 19) rfl).trans
          ((hcp 1 19 (by omega) (by omega) (bpt 0 19) rfl).trans
            (hin 0 19 (by omega) (by omega) 2 rfl))))
  have hfk := eval_fork3 he T 21 (by omega) (inV portIn 0) (inV portIn 1) (inV portIn 2)
    h0_21 h1_21 h2_21 (fun r c hr hc => by
      have hn : nInSpec r c = none := nInSpec_none_of_not_box (by omega)
      cases hf : fork3Spec 21 (by omega) r c with
      | none => trivial
      | some cs =>
        have hns : nSplitSpec r c = some cs :=
          nSplitSpec_of_fork3 (by omega) (by omega) hn hf
        have hm := hmatch r c (by omega) (by omega); rw [hns] at hm
        cases cs with
        | copy s => exact hm
        | add s1 s2 w1 w2 =>
          have hwt := fork3Spec_add_weights 21 (by omega) hf
          exact hm hwt.1 hwt.2
        | _ => trivial)
  have hR0 := (hcp 0 32 (by omega) (by omega) (bpt 0 31) rfl).trans
    ((hcp 0 31 (by omega) (by omega) (bpt 0 30) rfl).trans hfk.1)
  have hR1 := (hcp 1 32 (by omega) (by omega) (bpt 1 31) rfl).trans
    ((hcp 1 31 (by omega) (by omega) (bpt 1 30) rfl).trans hfk.2.1)
  have hR2 := (hcp 2 32 (by omega) (by omega) (bpt 2 31) rfl).trans
    ((hcp 2 31 (by omega) (by omega) (bpt 2 30) rfl).trans hfk.2.2.1)
  have hL6 : val (T (bpt 6 19)) = inV portIn 2 := by
    have h630 := (hcp 6 30 (by omega) (by omega) (bpt 5 30) rfl).trans hfk.2.2.2.2.2
    have hgo : ∀ k (hk : k ≤ 11),
        val (T (bpt 6 (30 - k) (by omega) (by omega))) = inV portIn 2 := by
      intro k; induction k with
      | zero => intro _; exact h630
      | succ k ih =>
        intro hk
        refine (hcp 6 (30 - (k + 1)) (by omega) (by omega)
          (bpt 6 (30 - k) (by omega) (by omega)) ?_).trans (ih (by omega))
        exact (nSplitSpec_row6 (by omega)).trans
          (congrArg (some ∘ CellSpec.copy) (bpt_congr rfl (by omega)))
    exact hgo 11 le_rfl
  have hL7 : val (T (bpt 7 19)) = inV portIn 1 := by
    have h731 := (hcp 7 31 (by omega) (by omega) (bpt 6 31) rfl).trans
      ((hcp 6 31 (by omega) (by omega) (bpt 5 31) rfl).trans
        ((hcp 5 31 (by omega) (by omega) (bpt 4 31) rfl).trans
          ((hcp 4 31 (by omega) (by omega) (bpt 4 30) rfl).trans hfk.2.2.2.2.1)))
    have hgo : ∀ k (hk : k ≤ 12),
        val (T (bpt 7 (31 - k) (by omega) (by omega))) = inV portIn 1 := by
      intro k; induction k with
      | zero => intro _; exact h731
      | succ k ih =>
        intro hk
        refine (hcp 7 (31 - (k + 1)) (by omega) (by omega)
          (bpt 7 (31 - k) (by omega) (by omega)) ?_).trans (ih (by omega))
        exact (nSplitSpec_row7 (by omega)).trans
          (congrArg (some ∘ CellSpec.copy) (bpt_congr rfl (by omega)))
    exact hgo 12 le_rfl
  have hL8 : val (T (bpt 8 19)) = inV portIn 0 := by
    have h832 := (hcp 8 32 (by omega) (by omega) (bpt 7 32) rfl).trans
      ((hcp 7 32 (by omega) (by omega) (bpt 6 32) rfl).trans
        ((hcp 6 32 (by omega) (by omega) (bpt 5 32) rfl).trans
          ((hcp 5 32 (by omega) (by omega) (bpt 4 32) rfl).trans
            ((hcp 4 32 (by omega) (by omega) (bpt 3 32) rfl).trans
              ((hcp 3 32 (by omega) (by omega) (bpt 3 31) rfl).trans
                ((hcp 3 31 (by omega) (by omega) (bpt 3 30) rfl).trans
                  hfk.2.2.2.1))))))
    have hgo : ∀ k (hk : k ≤ 13),
        val (T (bpt 8 (32 - k) (by omega) (by omega))) = inV portIn 0 := by
      intro k; induction k with
      | zero => intro _; exact h832
      | succ k ih =>
        intro hk
        refine (hcp 8 (32 - (k + 1)) (by omega) (by omega)
          (bpt 8 (32 - k) (by omega) (by omega)) ?_).trans (ih (by omega))
        exact (nSplitSpec_row8 (by omega)).trans
          (congrArg (some ∘ CellSpec.copy) (bpt_congr rfl (by omega)))
    exact hgo 13 le_rfl
  exact ⟨hR0, hR1, hR2, hL6, hL7, hL8⟩

/-- Complete symbolic verification of `bpB` (`N = IN₁`, `S = IN₂`, `E = OUT₁`, `W = OUT₂`). -/
lemma eval_bpB {al be ga xL yL inV val}
    (he : BoxEvalAt (F := F) (n := n) bpB al be ga xL yL inV val) :
    let uxy := inV 2 0; let uy := inV 2 1; let ux := inV 2 2
    let wxy := inV 0 0; let wy := inV 0 1; let wx := inV 0 2
    let vx := C al * ux + C be * wx
    let vy := C al * uy + C be * wy
    let vxy := C al * uxy + C be * wxy + C ga * (ux * wy + uy * wx)
    val (portPt 1 0) = vx ∧ val (portPt 1 1) = vy ∧ val (portPt 1 2) = vxy ∧
    val (portPt 3 0) = vx ∧ val (portPt 3 1) = vy ∧ val (portPt 3 2) = vxy ∧
    val (bpt 2 47) = ux ∧ val (bpt 3 48) = wy ∧
    val (bpt 4 47) = uy ∧ val (bpt 5 48) = wx ∧
    val (rot180Pt (bpt 2 47)) = wx ∧ val (rot180Pt (bpt 3 48)) = uy ∧
    val (rot180Pt (bpt 4 47)) = wy ∧ val (rot180Pt (bpt 5 48)) = ux := by
  dsimp only
  have hN := eval_nSplit_generic he id 2 fun r c hr hc => by
    have hbp : bpB (bpt r c (by omega) (by omega)) = (nSplitSpec r c).getD .empty :=
      bpB_of_north hr hc
    cases h : nSplitSpec r c with
    | none => trivial
    | some cs =>
      rw [h] at hbp
      cases cs with
      | extIn p j =>
        fin_cases p
        · trivial
        · trivial
        · exact hbp
        · trivial
      | copy s => exact hbp
      | add s1 s2 w1 w2 => intro _ _; exact hbp
      | _ => trivial
  have hS := eval_nSplit_generic he rot180Pt 0 fun r c hr hc => by
    have hbp : bpB (rot180Pt (bpt r c (by omega) (by omega))) =
        ((nSplitSpec r c).map CellSpec.rot180).getD .empty :=
      bpB_of_south hr hc
    cases h : nSplitSpec r c with
    | none => trivial
    | some cs =>
      rw [h] at hbp
      cases cs with
      | extIn p j =>
        fin_cases p
        · trivial
        · trivial
        · simpa using hbp
        · trivial
      | copy s => simpa using hbp
      | add s1 s2 w1 w2 =>
        intro hw1 hw2
        rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;> simpa using hbp
      | _ => trivial
  have hR := eval_halfBox he id 33 (by omega) (by omega) false
    (inV 2 2) (inV 2 1) (inV 2 0) (inV 0 2) (inV 0 1) (inV 0 0)
    hN.1 hN.2.1 hN.2.2.1
    (by simpa [rot180Pt_bpt] using hS.2.2.2.2.2)
    (by simpa [rot180Pt_bpt] using hS.2.2.2.2.1)
    (by simpa [rot180Pt_bpt] using hS.2.2.2.1)
    (fun r c hr hc => by
      have hbp : bpB (bpt r c (by omega) (by omega)) =
          (halfBoxSpec 33 (by omega) (by omega) r c).getD .empty :=
        bpB_of_right (by omega) ⟨hc.1, by omega⟩
      cases h : halfBoxSpec 33 (by omega) (by omega) r c with
      | none => trivial
      | some cs =>
        rw [h] at hbp
        cases cs with
        | copy _ => exact hbp
        | add _ _ _ _ => exact hbp
        | mul _ _ => exact hbp
        | _ => trivial)
  have hL := eval_halfBox he rot180Pt 33 (by omega) (by omega) true
    (inV 0 2) (inV 0 1) (inV 0 0) (inV 2 2) (inV 2 1) (inV 2 0)
    hS.1 hS.2.1 hS.2.2.1
    (by simpa [rot180Pt_bpt] using hN.2.2.2.2.2)
    (by simpa [rot180Pt_bpt] using hN.2.2.2.2.1)
    (by simpa [rot180Pt_bpt] using hN.2.2.2.1)
    (fun r c hr hc => by
      have hbp : bpB (rot180Pt (bpt r c (by omega) (by omega))) =
          ((halfBoxSpec 33 (by omega) (by omega) r c).map CellSpec.rot180).getD .empty :=
        bpB_of_left (by omega) ⟨hc.1, by omega⟩
      cases h : halfBoxSpec 33 (by omega) (by omega) r c with
      | none => trivial
      | some cs =>
        rw [h] at hbp
        cases cs with
        | copy s => simpa using hbp
        | mul s1 s2 => simpa using hbp
        | add s1 s2 w1 w2 =>
          cases w1 <;> cases w2 <;> simpa [swapABTag] using hbp
        | _ => trivial)
  simp only [Bool.false_eq_true, ↓reduceIte] at hR
  simp only [↓reduceIte] at hL
  refine ⟨hR.2.2.1, hR.2.1, hR.1, ?_, ?_, ?_, hR.2.2.2.1, hR.2.2.2.2.1,
    hR.2.2.2.2.2.1, hR.2.2.2.2.2.2, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  · have hW0 : rot180Pt (bpt 2 51) = portPt 3 0 := rfl
    rw [← hW0, hL.2.2.1]; ring
  · have hW1 : rot180Pt (bpt 1 51) = portPt 3 1 := rfl
    rw [← hW1, hL.2.1]; ring
  · have hW2 : rot180Pt (bpt 0 51) = portPt 3 2 := rfl
    rw [← hW2, hL.1]; ring

end BoxEval

end Papers.arxiv_2509_11322
