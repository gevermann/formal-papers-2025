module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Christopher Jefferson,
   Struan McCartney, "Digraph-defined external difference families and new circular external
   difference families", arXiv:2504.20959, https://arxiv.org/abs/2504.20959v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20959.Cyclotomic
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Tactic.LinearCombination

/-!
# Cyclotomic `(243, 11, 22, 20)`-SEDF in `GF(243)` and Star `K_{10,1}^*`-EDF

This module formalizes Example 6.1 (Section 6, lines 666–670 of Huczynska, Jefferson, and
McCartney, `arXiv:2504.20959`): the cyclotomic `(243, 11, 22, 20)`-strong external difference
family in `GF(243)`, the induced `(243, 11, 22, 20; K_{10,1}^*)`-EDFs at every star center, and
the block-counting counterexamples for the misprinted `(243, 11, 22, 2; K_{10,1}^*)`-CEDF
designation in line 669, under standard Lean axioms.

## Main declarations

- `isSEDF_cyclotomicBlocks_243`: the `11` cyclotomic classes of order `11` in any finite field of
  order `243` form a `(243, 11, 22, 20)`-SEDF.
- `isDigraphEDF_starBlocksAt_cyclotomicBlocks_243`: placing any `C_i^{11}` at the star center
  gives a `(243, 11, 22, 20; K_{10,1}^*)`-EDF.
- `exists_isSEDF_galoisField_243`: concrete existence in `GaloisField 3 5`.
- `not_isDigraphEDF_orientedCompleteBipartite_243_two`: impossibility of a
  `(243, 11, 22, 2; K_{10,1}^*)`-EDF in any additive group of order `243`.
- `not_isCEDF_243_eleven_twentytwo_two`, `not_isCEDF_243_eleven_twentytwo_twenty`: impossibility
  of a `(243, 11, 22, λ)`-`c`-CEDF for `λ ∈ {2, 20}` in any additive group of order `243`.

## Source correspondence

- `HucJefMcCPaper_revArxiv.tex`:
  - Section 6 (`H-defined EDFs when H is complete bipartite`, lines 666–670):
    `isSEDF_cyclotomicBlocks_243`, `isDigraphEDF_starBlocksAt_cyclotomicBlocks_243`,
    `exists_isSEDF_galoisField_243`.

## Formalization Notes

- In Section 6, Example 6.1 (line 669 of `arXiv:2504.20959`), the text prints
  `(243, 11, 22, 2; K_{10,1}^*)`-CEDF for the star-defined family obtained from the
  `(243, 11, 22, 20)`-SEDF (`10 * 22^2 = 4840 = 20 * 242`, whereas `2 * 242 = 484` and
  `11 * 22^2 = 5324`; see `not_isDigraphEDF_orientedCompleteBipartite_243_two`,
  `not_isCEDF_243_eleven_twentytwo_two`, and `not_isCEDF_243_eleven_twentytwo_twenty`).
-/

@[expose] public section

namespace Papers.arxiv_2504_20959

open Finset

section GF243

open scoped Polynomial

private abbrev Vec5 := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

private def mulThetaVec (v : Vec5) : Vec5 :=
  (-v.2.2.2.2, v.1 + v.2.2.2.2, v.2.1, v.2.2.1, v.2.2.2.1)

private def mulTheta11Vec (v : Vec5) : Vec5 :=
  (-v.2.2.1 - v.2.2.2.1 - v.2.2.2.2, v.1 + v.2.2.1, v.1 + v.2.1 + v.2.2.2.1,
    v.1 + v.2.1 + v.2.2.1 + v.2.2.2.2, v.2.1 + v.2.2.1 + v.2.2.2.1)

private lemma mulTheta11Vec_eq (v : Vec5) : mulThetaVec^[11] v = mulTheta11Vec v := by
  rcases v with ⟨a, b, c, d, e⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, mulThetaVec,
    mulTheta11Vec, Prod.mk.injEq]
  have h3 : (3 : ZMod 3) = 0 := rfl
  exact ⟨by linear_combination d * h3, by linear_combination (e - d) * h3,
    by linear_combination -(a + e) * h3, by linear_combination -b * h3,
    by linear_combination -c * h3⟩

private def powThetaVec : ℕ → Vec5
  | 0 => (1, 0, 0, 0, 0)
  | n + 1 => mulThetaVec (powThetaVec n)

private def powTheta11Vec : ℕ → Vec5
  | 0 => (1, 0, 0, 0, 0)
  | s + 1 => mulTheta11Vec (powTheta11Vec s)

private lemma powThetaVec_add (k n : ℕ) :
    powThetaVec (k + n) = mulThetaVec^[n] (powThetaVec k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, powThetaVec, ih, Function.iterate_succ_apply']

private lemma powTheta11Vec_eq (s : ℕ) : powTheta11Vec s = powThetaVec (11 * s) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [powTheta11Vec, ih, ← mulTheta11Vec_eq, ← powThetaVec_add, Nat.mul_succ]

private def iterateList {α : Type*} (step : α → α) : ℕ → α → List α
  | 0, _ => []
  | n + 1, x => x :: iterateList step n (step x)

private lemma iterateList_eq {α : Type*} (step : α → α) (seq : ℕ → α)
    (hseq : ∀ k, seq (k + 1) = step (seq k)) (n k : ℕ) :
    iterateList step n (seq k) = (List.range n).map (fun i ↦ seq (k + i)) := by
  induction n generalizing k with
  | zero => simp [iterateList]
  | succ n ih =>
    rw [iterateList, List.range_succ_eq_map, List.map_cons, List.map_map, ← hseq k]
    simpa [Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)

private def c0PtsFast : List Vec5 := iterateList mulTheta11Vec 22 (1, 0, 0, 0, 0)

private lemma c0PtsFast_eq :
    c0PtsFast = (List.range 22).map (fun s ↦ powThetaVec (11 * s)) := by
  have h1 : c0PtsFast = (List.range 22).map powTheta11Vec := by
    simpa [c0PtsFast, powTheta11Vec] using
      iterateList_eq mulTheta11Vec powTheta11Vec (fun _ ↦ rfl) 22 0
  exact h1.trans (List.map_congr_left fun s _ ↦ powTheta11Vec_eq s)

private def smallThetaTable : List Vec5 := iterateList mulThetaVec 11 (1, 0, 0, 0, 0)

private lemma smallThetaTable_get_bang {r : Fin 11} :
    smallThetaTable[r.val]! = powThetaVec r.val := by
  have htab : smallThetaTable = (List.range 11).map powThetaVec := by
    simpa [smallThetaTable, powThetaVec] using
      iterateList_eq mulThetaVec powThetaVec (fun _ ↦ rfl) 11 0
  have hlen : r.val < smallThetaTable.length := by
    rw [htab, List.length_map, List.length_range]; exact r.isLt
  rw [getElem!_pos smallThetaTable r.val hlen]
  simp only [htab, List.getElem_map, List.getElem_range]

private def c0DiffCount (r : Fin 11) : ℕ :=
  let tgt := smallThetaTable[r.val]!
  (c0PtsFast.map fun x ↦ c0PtsFast.countP (fun y ↦ x - y == tgt)).sum

private lemma vec5_pow_checks :
    powTheta11Vec 22 = (1, 0, 0, 0, 0) ∧
    powTheta11Vec 11 = (2, 0, 0, 0, 0) ∧
    powTheta11Vec 2 = (1, 1, 2, 2, 0) := by decide

private lemma c0DiffCount_eq :
    ∀ r : Fin 11, c0DiffCount r = if r.val = 0 then 1 else 2 := by decide

private lemma charP_three_of_card_243 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 243) : CharP F 3 := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have hp_prime : Nat.Prime p := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨n, _, hn⟩ := FiniteField.card F p
  have hp_dvd : p ∣ 3 ^ 5 := by
    have : p ∣ p ^ (n : ℕ) := dvd_pow_self p (PNat.ne_zero n)
    rwa [← hn, hq] at this
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) (hp_prime.dvd_of_dvd_pow hp_dvd)
  have hge : 2 ≤ p := hp_prime.two_le
  have hp3 : p = 3 := by interval_cases p <;> omega
  rwa [hp3] at hp

private lemma dvd_x243_sub_x_of_charP_three {R : Type*} [CommRing R] [CharP R 3] :
    (Polynomial.X ^ 5 - Polynomial.X + 1 : R[X]) ∣ (Polynomial.X ^ 243 - Polynomial.X : R[X]) := by
  have hC3 : (3 : R[X]) = 0 := by
    rw [← Polynomial.C_ofNat]; simp [show (3 : R) = 0 by exact_mod_cast CharP.cast_eq_zero R 3]
  let f : R[X] := Polynomial.X ^ 5 - Polynomial.X + 1
  let r9 : R[X] := -Polynomial.X ^ 4 + Polynomial.X - 1
  let r27 : R[X] := -Polynomial.X ^ 4 - Polynomial.X ^ 2 - 1
  let r81 : R[X] := -Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X - 1
  have step : ∀ a b c : R[X], f ∣ a - b → f ∣ b ^ 3 - c → f ∣ a ^ 3 - c := fun a b c h1 h2 ↦ by
    have hcube : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    have hsum : a ^ 3 - b ^ 3 + (b ^ 3 - c) = a ^ 3 - c := by ring
    exact hsum ▸ dvd_add (hcube ▸ dvd_mul_of_dvd_left h1 _) h2
  have hd9 : f ∣ Polynomial.X ^ 9 - r9 := ⟨Polynomial.X ^ 4 + 1, by dsimp [f, r9]; ring⟩
  have hd27 : f ∣ r9 ^ 3 - r27 := ⟨-Polynomial.X ^ 7 - Polynomial.X ^ 3 + Polynomial.X ^ 2, by
    linear_combination (Polynomial.X ^ 9 - Polynomial.X ^ 8 - Polynomial.X ^ 6 +
      2 * Polynomial.X ^ 5 - Polynomial.X ^ 4 + Polynomial.X ^ 3 - Polynomial.X ^ 2 +
      Polynomial.X) * hC3⟩
  have hd81 : f ∣ r27 ^ 3 - r81 :=
    ⟨-Polynomial.X ^ 7 - Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.X, by
      linear_combination (-Polynomial.X ^ 10 - 2 * Polynomial.X ^ 8 - 2 * Polynomial.X ^ 6 -
        2 * Polynomial.X ^ 4 + Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2) * hC3⟩
  have hd243 : f ∣ r81 ^ 3 - Polynomial.X :=
    ⟨-Polynomial.X ^ 7 - Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X ^ 2 +
        Polynomial.X - 1, by
      linear_combination (-Polynomial.X ^ 11 + 3 * Polynomial.X ^ 9 + Polynomial.X ^ 8 -
        4 * Polynomial.X ^ 7 - 2 * Polynomial.X ^ 6 + 4 * Polynomial.X ^ 5 +
        Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3) * hC3⟩
  have h27 : f ∣ Polynomial.X ^ 27 - r27 := by
    simpa [← pow_mul] using step (Polynomial.X ^ 9) r9 r27 hd9 hd27
  have h81 : f ∣ Polynomial.X ^ 81 - r81 := by
    simpa [← pow_mul] using step (Polynomial.X ^ 27) r27 r81 h27 hd81
  simpa [← pow_mul] using step (Polynomial.X ^ 81) r81 Polynomial.X h81 hd243

private lemma exists_root_x5_sub_x_add_one {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 243) : ∃ θ : F, θ ^ 5 = θ - 1 := by
  have : CharP F 3 := charP_three_of_card_243 hq
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Algebra (ZMod 3) F := ZMod.algebra F 3
  have hsplits_F : Polynomial.Splits (Polynomial.X ^ 243 - Polynomial.X : F[X]) := by
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, hq] using
      (FiniteField.splits_X_pow_card_sub_X (K := F) 3)
  have hsplits_f : Polynomial.Splits (Polynomial.X ^ 5 - Polynomial.X + 1 : F[X]) :=
    hsplits_F.of_dvd (Polynomial.X_pow_sub_X_ne_zero (by decide : 1 < 243))
      dvd_x243_sub_x_of_charP_three
  have hdeg : (Polynomial.X ^ 5 - Polynomial.X + 1 : F[X]).degree ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : F[X] ↦ p.coeff 5) (Polynomial.eq_C_of_degree_le_zero h0.le)
    simp [Polynomial.coeff_X] at hc
  obtain ⟨θ, hθ⟩ := hsplits_f.exists_eval_eq_zero hdeg
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hθ
  exact ⟨θ, by linear_combination hθ⟩

private def evalVec5 {F : Type*} [Field F] [CharP F 3] (θ : F) : Vec5 →+ F where
  toFun v :=
    let φ : ZMod 3 →+* F := ZMod.castHom (dvd_refl 3) F
    φ v.1 + φ v.2.1 * θ + φ v.2.2.1 * θ ^ 2 + φ v.2.2.2.1 * θ ^ 3 + φ v.2.2.2.2 * θ ^ 4
  map_zero' := by simp
  map_add' u v := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring

private lemma evalVec5_mulThetaVec {F : Type*} [Field F] [CharP F 3] {θ : F}
    (hθ : θ ^ 5 = θ - 1) (v : Vec5) :
    evalVec5 θ (mulThetaVec v) = θ * evalVec5 θ v := by
  rcases v with ⟨a, b, c, d, e⟩
  simp only [evalVec5, mulThetaVec, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_neg, map_add]
  linear_combination -ZMod.castHom (dvd_refl 3) F e * hθ

private lemma evalVec5_powThetaVec {F : Type*} [Field F] [CharP F 3] {θ : F}
    (hθ : θ ^ 5 = θ - 1) (k : ℕ) : evalVec5 θ (powThetaVec k) = θ ^ k := by
  induction k with
  | zero => simp [powThetaVec, evalVec5]
  | succ k ih => rw [powThetaVec, evalVec5_mulThetaVec hθ, ih, pow_succ']

private lemma evalVec5_powTheta11Vec {F : Type*} [Field F] [CharP F 3] {θ : F}
    (hθ : θ ^ 5 = θ - 1) (s : ℕ) : evalVec5 θ (powTheta11Vec s) = θ ^ (11 * s) := by
  rw [powTheta11Vec_eq, evalVec5_powThetaVec hθ]

private lemma isPrimitiveElement_theta_243 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 243) {θ : F} (hθ : θ ^ 5 = θ - 1) :
    ∃ u : Fˣ, (u : F) = θ ∧ IsPrimitiveElement u := by
  have : CharP F 3 := charP_three_of_card_243 hq
  have hchar3 : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  let u : Fˣ := Units.mk0 θ (by rintro rfl; simp at hθ)
  have h2 : (2 : ZMod 3) = -1 := rfl
  have hpow11 : ∀ s, ((u ^ (11 * s) : Fˣ) : F) = evalVec5 θ (powTheta11Vec s) := fun s ↦ by
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, evalVec5_powTheta11Vec hθ]
  have hu242 : u ^ 242 = 1 := Units.ext <| by
    simpa [evalVec5, vec5_pow_checks.1] using hpow11 22
  have hu121 : u ^ 121 ≠ 1 := fun h ↦ by
    have he : evalVec5 θ (powTheta11Vec 11) = 1 := (hpow11 11).symm.trans (congrArg Units.val h)
    simp only [vec5_pow_checks.2.1, evalVec5, h2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_neg,
      map_one, map_zero, zero_mul, add_zero] at he
    exact one_ne_zero (α := F) (by linear_combination hchar3 + he)
  have hu22 : u ^ 22 ≠ 1 := fun h ↦ by
    have he : evalVec5 θ (powTheta11Vec 2) = 1 := (hpow11 2).symm.trans (congrArg Units.val h)
    simp only [vec5_pow_checks.2.2, evalVec5, h2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_neg,
      map_one, map_zero, one_mul, neg_mul, zero_mul, add_zero] at he
    exact one_ne_zero (α := F) (by
      linear_combination -(1 + (θ ^ 2 - 1) * (θ ^ 2 - θ - 1)) * he -
        (θ ^ 2 - 1) * hθ + (θ ^ 2 - 1) * (θ ^ 3 - θ) * hchar3)
  have hdvd : orderOf u ∣ 242 := orderOf_dvd_of_pow_eq_one hu242
  have hnd121 : ¬ orderOf u ∣ 121 := mt orderOf_dvd_iff_pow_eq_one.mp hu121
  have hnd22 : ¬ orderOf u ∣ 22 := mt orderOf_dvd_iff_pow_eq_one.mp hu22
  have hd2 : 2 ∣ orderOf u := by
    by_contra h
    exact hnd121 (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr h).symm
      |>.dvd_of_dvd_mul_left (show orderOf u ∣ 2 * 121 from hdvd))
  obtain ⟨m, hm⟩ := hd2
  have hm_dvd : m ∣ 11 ^ 2 :=
    (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (show 2 * m ∣ 2 * 11 ^ 2 from hm ▸ hdvd)
  rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hm_dvd with ⟨k, hk, rfl⟩
  have hord : orderOf u = 242 := by
    interval_cases k
    · exact absurd (hm ▸ (by decide : 2 * 11 ^ 0 ∣ 22)) hnd22
    · exact absurd (hm ▸ (by decide : 2 * 11 ^ 1 ∣ 22)) hnd22
    · exact hm
  exact ⟨u, rfl, by rw [isPrimitiveElement_iff, hq, hord]⟩

private lemma evalVec5_surjective {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (hq : Fintype.card F = 243) {θ : F} (hθ : θ ^ 5 = θ - 1) :
    Function.Surjective (evalVec5 θ) := by
  obtain ⟨u, hu_val, hu⟩ := isPrimitiveElement_theta_243 hq hθ
  intro x
  by_cases hx : x = 0
  · subst hx; exact ⟨0, map_zero (evalVec5 θ)⟩
  · obtain ⟨k, _, hk⟩ := hu.exists_pow_eq (Units.mk0 x hx)
    exact ⟨powThetaVec k, by
      rw [evalVec5_powThetaVec hθ k, ← hu_val, ← Units.val_pow_eq_pow_val, hk, Units.val_mk0]⟩

private noncomputable def evalVec5Equiv {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (hq : Fintype.card F = 243) {θ : F} (hθ : θ ^ 5 = θ - 1) : Vec5 ≃+ F :=
  AddEquiv.ofBijective (evalVec5 θ)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨evalVec5_surjective hq hθ, by simp [hq]⟩)

@[simp]
private lemma evalVec5Equiv_apply {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (hq : Fintype.card F = 243) {θ : F} (hθ : θ ^ 5 = θ - 1) (v : Vec5) :
    evalVec5Equiv hq hθ v = evalVec5 θ v := rfl

private lemma sum_map_listRange {α : Type*} (n : ℕ) (f : ℕ → α) (g : α → ℕ) :
    ((List.range n).map fun k ↦ g (f k)).sum = ∑ k ∈ Finset.range n, g (f k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

private lemma countP_map_listRange {α : Type*} (n : ℕ) (f : ℕ → α) (p : α → Bool) :
    ((List.range n).map f).countP p = ∑ k ∈ Finset.range n, if p (f k) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.countP_append,
      List.countP_cons, List.countP_nil, ih, Finset.sum_range_succ]
    cases p (f n) <;> simp

private lemma addDiffCount_image_range_eq {G : Type*} [AddGroup G] [DecidableEq G]
    {n : ℕ} {f : ℕ → G} (hinj : Set.InjOn f (Finset.range n)) (tgt : G) :
    Finset.addDiffCount ((Finset.range n).image f) ((Finset.range n).image f) tgt =
      ∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n, if f s - f t = tgt then 1 else 0 := by
  have hbij : #(((Finset.range n).image f ×ˢ (Finset.range n).image f).filter
      fun p ↦ p.1 + -p.2 = tgt) =
      #((Finset.range n ×ˢ Finset.range n).filter fun p ↦ f p.1 - f p.2 = tgt) := by
    symm
    refine Finset.card_bij (fun p _ ↦ (f p.1, f p.2)) ?_ ?_ ?_
    · rintro ⟨s, t⟩ hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨Finset.mem_image_of_mem _ hp.1.1, Finset.mem_image_of_mem _ hp.1.2⟩,
        by simpa [sub_eq_add_neg] using hp.2⟩
    · rintro ⟨s₁, t₁⟩ hp₁ ⟨s₂, t₂⟩ hp₂ heq
      rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      exact Prod.ext (hinj hp₁.1.1 hp₂.1.1 (Prod.mk.inj heq).1)
        (hinj hp₁.1.2 hp₂.1.2 (Prod.mk.inj heq).2)
    · rintro ⟨x, y⟩ hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rcases Finset.mem_image.mp hp.1.1 with ⟨s, hs, rfl⟩
      rcases Finset.mem_image.mp hp.1.2 with ⟨t, ht, rfl⟩
      exact ⟨(s, t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, ht⟩,
        by simpa [sub_eq_add_neg] using hp.2⟩, rfl⟩
  rw [Finset.addDiffCount_def, hbij, Finset.card_filter, Finset.sum_product]

private lemma c0DiffCount_eq_sum (r : Fin 11) :
    c0DiffCount r = ∑ s ∈ Finset.range 22, ∑ t ∈ Finset.range 22,
      if powThetaVec (11 * s) - powThetaVec (11 * t) = powThetaVec r.val then 1 else 0 := by
  dsimp [c0DiffCount]
  rw [smallThetaTable_get_bang, c0PtsFast_eq, List.map_map, Function.comp_def,
    sum_map_listRange 22 (fun s ↦ powThetaVec (11 * s))
      (fun x ↦ ((List.range 22).map fun s ↦ powThetaVec (11 * s)).countP
        (fun y ↦ x - y == powThetaVec r.val))]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [countP_map_listRange 22 (fun t ↦ powThetaVec (11 * t)) _]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [beq_iff_eq]

private def mulLeftAddEquiv {F : Type*} [Field F] (u : Fˣ) : F ≃+ F where
  toFun x := (u : F) * x
  invFun x := ((u⁻¹ : Fˣ) : F) * x
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' x y := mul_add (u : F) x y

private lemma addDiffCount_image_mul_units {F : Type*} [Field F] [DecidableEq F] (u : Fˣ)
    (A B : Finset F) (g : F) :
    Finset.addDiffCount (A.image ((u : F) * ·)) (B.image ((u : F) * ·)) g =
      Finset.addDiffCount A B (((u⁻¹ : Fˣ) : F) * g) := by
  have hmap : ∀ S : Finset F, S.image ((u : F) * ·) = S.map (mulLeftAddEquiv u).toEmbedding :=
    fun S ↦ by rw [Finset.map_eq_image]; rfl
  have hg : g = mulLeftAddEquiv u (((u⁻¹ : Fˣ) : F) * g) := by
    change g = (u : F) * (((u⁻¹ : Fˣ) : F) * g); rw [← mul_assoc, Units.mul_inv, one_mul]
  rw [hmap A, hmap B]; conv_lhs => rw [hg]
  exact Finset.addDiffCount_map_addEquiv (mulLeftAddEquiv u) A B _

private lemma addDiffCount_c0_243 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 243) {α : Fˣ} (hα : IsPrimitiveElement α) {g : F} (hg : g ≠ 0) :
    Finset.addDiffCount (cyclotomicClass 11 22 α 0) (cyclotomicClass 11 22 α 0) g =
      if g ∈ cyclotomicClass 11 22 α 0 then 1 else 2 := by
  have hq' : Fintype.card F = 11 * 22 + 1 := hq
  obtain ⟨θ, hθ⟩ := exists_root_x5_sub_x_add_one hq
  obtain ⟨u, hu_val, hu⟩ := isPrimitiveElement_theta_243 hq hθ
  have : CharP F 3 := charP_three_of_card_243 hq
  rw [cyclotomicClass_zero_congr hq' hα hu]
  have he_pow : ∀ k : ℕ, evalVec5Equiv hq hθ (powThetaVec k) = ((u ^ k : Fˣ) : F) := fun k ↦ by
    rw [evalVec5Equiv_apply, evalVec5_powThetaVec hθ k, ← hu_val, Units.val_pow_eq_pow_val]
  let c0V : Finset Vec5 := (Finset.range 22).image (fun s ↦ powThetaVec (11 * s))
  have hc0_map : c0V.map (evalVec5Equiv hq hθ).toEmbedding = cyclotomicClass 11 22 u 0 := by
    ext x; simp only [Finset.mem_map, c0V, Finset.mem_image, Finset.mem_range,
      mem_cyclotomicClass_iff, add_zero]
    exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hvx⟩ ↦ ⟨s, hs, (he_pow (11 * s)).symm.trans hvx⟩,
      fun ⟨s, hs, hx⟩ ↦ ⟨powThetaVec (11 * s), ⟨s, hs, rfl⟩, (he_pow (11 * s)).trans hx⟩⟩
  have hinj_s : Set.InjOn (fun s : ℕ ↦ powThetaVec (11 * s)) (Finset.range 22) := by
    intro s₁ hs₁ s₂ hs₂ hseq
    rw [Finset.mem_coe, Finset.mem_range] at hs₁ hs₂
    have heq_F : ((u ^ (11 * s₁) : Fˣ) : F) = ((u ^ (11 * s₂) : Fˣ) : F) := by
      simpa [he_pow] using congrArg (evalVec5Equiv hq hθ) hseq
    have hmod : 11 * s₁ ≡ 11 * s₂ [MOD 242] := by
      rw [← show orderOf u = 242 from by simpa [hq] using hu]
      exact (pow_eq_pow_iff_modEq).mp (Units.ext heq_F)
    have h1 : (11 * s₁) % (11 * 22) = (11 * s₂) % (11 * 22) := hmod
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 11) h1) hs₁ hs₂
  have hcount_base : ∀ r : Fin 11,
      Finset.addDiffCount (cyclotomicClass 11 22 u 0) (cyclotomicClass 11 22 u 0)
        ((u ^ r.val : Fˣ) : F) = if r.val = 0 then 1 else 2 := fun r ↦ by
    rw [← hc0_map, ← he_pow r.val,
      Finset.addDiffCount_map_addEquiv (evalVec5Equiv hq hθ) c0V c0V (powThetaVec r.val),
      addDiffCount_image_range_eq hinj_s, ← c0DiffCount_eq_sum, c0DiffCount_eq r]
  obtain ⟨k, _, hk⟩ := hu.exists_pow_eq (Units.mk0 g hg)
  have hgk : ((u ^ k : Fˣ) : F) = g := congrArg Units.val hk
  let r : Fin 11 := ⟨k % 11, Nat.mod_lt k (by decide)⟩
  let wu : Fˣ := u ^ (11 * (k / 11))
  have hw_mem : (wu : F) ∈ cyclotomicClass 11 22 u 0 :=
    (mem_cyclotomicClass_pow_iff hq' hu (11 * (k / 11)) 0).mpr (by simp)
  have himg : (cyclotomicClass 11 22 u 0).image ((wu : F) * ·) = cyclotomicClass 11 22 u 0 :=
    image_mul_of_mem_cyclotomicClass_zero hq' hu hw_mem 0
  have hinv_g : ((wu⁻¹ : Fˣ) : F) * g = ((u ^ r.val : Fˣ) : F) := by
    rw [← hgk, ← Units.val_mul, ← Nat.div_add_mod k 11, pow_add]
    exact congrArg Units.val (inv_mul_cancel_left wu (u ^ r.val))
  have hmem : g ∈ cyclotomicClass 11 22 u 0 ↔ r.val = 0 := by
    rw [← hgk, mem_cyclotomicClass_pow_iff hq' hu k 0, Nat.zero_mod]
  conv_lhs => rw [← himg]
  rw [addDiffCount_image_mul_units wu, hinv_g, hcount_base r]
  simp only [hmem]

private lemma addDiffCount_erase_zero {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (g : G) :
    Finset.addDiffCount A ((Finset.univ : Finset G).erase 0) g = #(A.erase g) := by
  rw [Finset.addDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp
    refine Finset.mem_erase.mpr ⟨?_, hp.1.1⟩
    rintro rfl
    exact hp.1.2.1 (neg_eq_zero.mp (add_left_cancel (hp.2.trans (add_zero _).symm)))
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : a₁ = a₂)
    rw [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext rfl (neg_inj.mp (add_left_cancel (hp₁.2.trans hp₂.2.symm)))
  · intro a ha
    rw [Finset.mem_erase] at ha
    refine ⟨(a, -g + a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha.2,
      Finset.mem_erase.mpr ⟨fun h0 ↦ ha.1 (neg_add_eq_zero.mp h0).symm, Finset.mem_univ _⟩⟩,
      by rw [neg_add_rev, neg_neg, add_neg_cancel_left]⟩, rfl⟩

/-- In any finite field `F` of order `243` with primitive element `α`, the `11` cyclotomic classes
of order `11` and size `22` form a `(243, 11, 22, 20)`-SEDF. -/
theorem isSEDF_cyclotomicBlocks_243 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 243) {α : Fˣ} (hα : IsPrimitiveElement α) :
    IsSEDF 243 11 22 20 (cyclotomicBlocks 11 22 α) := by
  classical
  have hq' : Fintype.card F = 11 * 22 + 1 := hq
  have hdisj := pairwise_disjoint_cyclotomicBlocks hq' hα
  have hcount_sum : ∀ (i : Fin 11) (s : Finset (Fin 11)) (x : F),
      (∑ j ∈ s, addDiffMultiset (cyclotomicBlocks 11 22 α i) (cyclotomicBlocks 11 22 α j)).count
        x = ∑ j ∈ s, Finset.addDiffCount (cyclotomicBlocks 11 22 α i)
          (cyclotomicBlocks 11 22 α j) x := fun i s x ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Multiset.count_add, count_addDiffMultiset, ih, Finset.sum_insert hj]
  rw [isSEDF_iff]
  refine ⟨by decide, hq, fun i ↦ card_cyclotomicClass hq' hα i.val, hdisj, fun i ↦ ?_⟩
  rw [eq_nsmul_nonZeroMultiset_iff]
  refine ⟨?_, fun g hg ↦ ?_⟩
  · rw [hcount_sum]
    exact Finset.sum_eq_zero fun j hj ↦
      Finset.addDiffCount_zero_eq_zero_of_disjoint (hdisj (Finset.mem_erase.mp hj).1.symm)
  · rw [hcount_sum]
    have hdisj_right : ∀ s : Finset (Fin 11),
        addDiffMultiset (cyclotomicBlocks 11 22 α i) (s.biUnion (cyclotomicBlocks 11 22 α)) =
          ∑ j ∈ s, addDiffMultiset (cyclotomicBlocks 11 22 α i) (cyclotomicBlocks 11 22 α j) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        have hdj : Disjoint (cyclotomicBlocks 11 22 α j)
            (s.biUnion (cyclotomicBlocks 11 22 α)) :=
          Finset.disjoint_left.mpr fun _ hxj hxs ↦ by
            rcases Finset.mem_biUnion.mp hxs with ⟨k, hk, hxk⟩
            exact Finset.disjoint_left.mp (hdisj (ne_of_mem_of_not_mem hk hj).symm) hxj hxk
        rw [Finset.biUnion_insert, ← Finset.disjUnion_eq_union _ _ hdj,
          addDiffMultiset_disjUnion_right, Finset.sum_insert hj, ih]
    have hsum_all : (∑ j : Fin 11, Finset.addDiffCount (cyclotomicBlocks 11 22 α i)
        (cyclotomicBlocks 11 22 α j) g) = #(cyclotomicBlocks 11 22 α i |>.erase g) := by
      have hm := congrArg (fun M : Multiset F ↦ M.count g) (hdisj_right Finset.univ)
      rw [biUnion_cyclotomicBlocks hq' hα, count_addDiffMultiset, hcount_sum,
        addDiffCount_erase_zero] at hm
      exact hm.symm
    have hself : Finset.addDiffCount (cyclotomicBlocks 11 22 α i) (cyclotomicBlocks 11 22 α i) g =
        if g ∈ cyclotomicBlocks 11 22 α i then 1 else 2 := by
      let u : Fˣ := α ^ i.val
      have himg : (cyclotomicClass 11 22 α 0).image ((u : F) * ·) =
          cyclotomicBlocks 11 22 α i := by
        rw [image_mul_pow_cyclotomicClass hq' hα 0 i.val, zero_add, Nat.mod_eq_of_lt i.isLt,
          cyclotomicBlocks_apply]
      have hmem_iff : (((u⁻¹ : Fˣ) : F) * g ∈ cyclotomicClass 11 22 α 0) ↔
          g ∈ cyclotomicBlocks 11 22 α i := by
        rw [← himg, Finset.mem_image]
        refine ⟨fun h ↦ ⟨_, h, by rw [← mul_assoc, Units.mul_inv, one_mul]⟩,
          fun ⟨x, hx, hxe⟩ ↦ by rwa [← hxe, ← mul_assoc, Units.inv_mul, one_mul]⟩
      conv_lhs => rw [← himg]
      rw [addDiffCount_image_mul_units u,
        addDiffCount_c0_243 hq hα (mul_ne_zero (Units.ne_zero _) hg)]
      simp only [hmem_iff]
    have hcard_i : #(cyclotomicBlocks 11 22 α i) = 22 := card_cyclotomicClass hq' hα i.val
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hself,
      Finset.card_erase_eq_ite, hcard_i] at hsum_all
    by_cases hgi : g ∈ cyclotomicBlocks 11 22 α i <;>
      simp only [hgi, ↓reduceIte] at hsum_all <;> omega

/-- For each `i : Fin 11`, placing `C_i^{11}` at the star center gives a
`(243, 11, 22, 20; K_{10,1}^*)`-digraph-defined EDF in any finite field of order `243`. -/
theorem isDigraphEDF_starBlocksAt_cyclotomicBlocks_243 {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 243) {α : Fˣ} (hα : IsPrimitiveElement α) (i : Fin 11) :
    IsDigraphEDF 243 11 22 20 (orientedCompleteBipartiteDigraph 10 1)
      (starBlocksAt (cyclotomicBlocks 11 22 α) i) :=
  (isSEDF_iff_forall_isDigraphEDF_star (by decide : 1 < 11)).mp
    (isSEDF_cyclotomicBlocks_243 hq hα) i

/-- Canonical `Fact (Nat.Prime 3)` instance scoped to `Papers.arxiv_2504_20959`. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Canonical `Fintype` structure on `GaloisField 3 5` scoped to `Papers.arxiv_2504_20959`. -/
noncomputable scoped instance instFintypeGaloisField35 : Fintype (GaloisField 3 5) :=
  Fintype.ofFinite (GaloisField 3 5)

/-- Concrete existence of a `(243, 11, 22, 20)`-SEDF formed by the cyclotomic classes of order `11`
in `GaloisField 3 5`. -/
theorem exists_isSEDF_galoisField_243 :
    ∃ α : (GaloisField 3 5)ˣ, IsPrimitiveElement α ∧
      IsSEDF 243 11 22 20 (cyclotomicBlocks 11 22 α) := by
  have hcard : Fintype.card (GaloisField 3 5) = 243 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 5 (by decide)]; decide
  obtain ⟨α, hα⟩ := exists_isPrimitiveElement (GaloisField 3 5)
  exact ⟨α, hα, isSEDF_cyclotomicBlocks_243 hcard hα⟩

/-- No family of `11` subsets of size `22` in any additive group of order `243` can form a
`(243, 11, 22, 2; K_{10,1}^*)`-EDF (`10 * 22^2 = 4840 ≠ 2 * 242 = 484`). -/
theorem not_isDigraphEDF_orientedCompleteBipartite_243_two {G : Type*} [AddGroup G] [Fintype G]
    (B : Fin 11 → Finset G) :
    ¬ IsDigraphEDF 243 11 22 2 (orientedCompleteBipartiteDigraph 10 1) B := by
  rintro ⟨hn, hl, _, _, hsum⟩
  have hcard := congrArg Multiset.card hsum
  rw [addDigraphDiffMultiset_def, Multiset.card_nsmul, card_nonZeroMultiset, hn] at hcard
  have hmap : ∀ s : Finset (Fin 11 × Fin 11),
      Multiset.card (∑ p ∈ s, addDiffMultiset (B p.2) (B p.1)) =
        ∑ p ∈ s, Multiset.card (addDiffMultiset (B p.2) (B p.1)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih => simp [Finset.sum_insert hp, ih]
  rw [hmap] at hcard
  simp_rw [card_addDiffMultiset, hl, Finset.sum_const, smul_eq_mul] at hcard
  have harcs : #(((Finset.univ : Finset (Fin 11)) ×ˢ Finset.univ).filter
      fun p : Fin 11 × Fin 11 ↦ (orientedCompleteBipartiteDigraph 10 1).Adj p.1 p.2) = 10 := by
    decide
  omega

/-- No family of `11` subsets of size `22` in any additive group of order `243` can form a
`(243, 11, 22, 2)`-`c`-CEDF (`11 * 22^2 = 5324 ≠ 2 * 242 = 484`). -/
theorem not_isCEDF_243_eleven_twentytwo_two {G : Type*} [AddGroup G] [Fintype G]
    (c : ℕ) (B : Fin 11 → Finset G) : ¬ IsCEDF 243 11 22 2 c B :=
  fun h ↦ by have := h.counting_eq; omega

/-- No family of `11` subsets of size `22` in any additive group of order `243` can form a
`(243, 11, 22, 20)`-`c`-CEDF (`11 * 22^2 = 5324 ≠ 20 * 242 = 4840`). -/
theorem not_isCEDF_243_eleven_twentytwo_twenty {G : Type*} [AddGroup G] [Fintype G]
    (c : ℕ) (B : Fin 11 → Finset G) : ¬ IsCEDF 243 11 22 20 c B :=
  fun h ↦ by have := h.counting_eq; omega

end GF243

end Papers.arxiv_2504_20959
