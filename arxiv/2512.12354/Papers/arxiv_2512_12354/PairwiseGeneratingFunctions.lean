module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and Carlitz Compositions", arXiv:2512.12354, https://arxiv.org/abs/2512.12354v1, DOI:
   https://doi.org/10.1016/j.tcs.2026.116156. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import Papers.arxiv_2512_12354.CompositionTables

/-!
# Pairwise-Relation Generating Functions for Compositions

Formalizes the generic pair-counting power series framework for `PairwiseEvenRel R` and its
identifications with `caLowerCount` and `caUpperCount` from Brian Hopkins and Aram
Tangboonduangjit, *"Arndt and Carlitz Compositions"*
(`ArndtCarlitz.tex`, `arXiv:2512.12354`, Sections 2–4), built on
`Papers.arxiv_2512_12354.CompositionTables` and
`PaperLib.Algebra.LinearRecurrence.GeneratingFunction`:

- **Algebraic and combinatorial helpers**: `Papers.arxiv_2512_12354.card_biUnion_image_concat`,
  `Papers.arxiv_2512_12354.eq_mul_invOfUnit_of_mul_eq`,
  `Papers.arxiv_2512_12354.mk_eq_coe_mul_inv_of_mul_eq`,
  `Papers.arxiv_2512_12354.cancel_one_sub_X_of_mul_eq`,
  `Papers.arxiv_2512_12354.coeff_one_sub_X_mul_mk`,
  `Papers.arxiv_2512_12354.coeff_one_sub_X_sq_mul_mk`,
  `Papers.arxiv_2512_12354.sum_fin_ite_mul`, `Papers.arxiv_2512_12354.degree_sub_X_sq_lt`,
  `Papers.arxiv_2512_12354.coe_C_two`, `Papers.arxiv_2512_12354.denomPoly_eq_of_coeffs_eq`,
  and `Papers.arxiv_2512_12354.isSolution_explicit`.
- **Pair-counting power series (`PairwiseEvenRel R`)**:
  `Papers.arxiv_2512_12354.posPairCount`, `Papers.arxiv_2512_12354.evenPairwiseCount`,
  `Papers.arxiv_2512_12354.oddPairwiseCount`, `Papers.arxiv_2512_12354.pairwiseCount`,
  `Papers.arxiv_2512_12354.evenPairwiseCount_of_pos`,
  `Papers.arxiv_2512_12354.oddPairwiseCount_eq_sum_range`, universal `R'⟦X⟧` identities
  (`Papers.arxiv_2512_12354.one_sub_mk_posPairCount_mul_mk_evenPairwiseCount`,
  `Papers.arxiv_2512_12354.one_sub_X_mul_mk_oddPairwiseCount`,
  `Papers.arxiv_2512_12354.one_sub_X_mul_mk_pairwiseCount`,
  `Papers.arxiv_2512_12354.one_sub_mk_posPairCount_mul_one_sub_X_mul_mk_pairwiseCount`), and
  polynomial-clearing identities (`Papers.arxiv_2512_12354.coe_mul_mk_even_of_pair`,
  `Papers.arxiv_2512_12354.coe_mul_mk_total_of_pair`,
  `Papers.arxiv_2512_12354.coe_mul_mk_odd_of_pair`).
- **Count identifications**: `Papers.arxiv_2512_12354.caLowerCount_eq_pairwiseCount`,
  `Papers.arxiv_2512_12354.caLowerEvenCount_eq_evenPairwiseCount`,
  `Papers.arxiv_2512_12354.caLowerOddCount_eq_oddPairwiseCount`,
  `Papers.arxiv_2512_12354.caUpperCount_eq_pairwiseCount`,
  `Papers.arxiv_2512_12354.caUpperEvenCount_eq_evenPairwiseCount`, and
  `Papers.arxiv_2512_12354.caUpperOddCount_eq_oddPairwiseCount`.

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`), Sections 2–4:
generic pair-counting generating function identities underlying `\label{gflower}` and
`\label{gfupper}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

open Combinatorics
open scoped Finset PowerSeries

/-! ### Shared algebraic and combinatorial helpers -/

/-- Cardinality of a disjoint `biUnion` over `s` formed by appending `n - i` to lists in `f i`. -/
theorem card_biUnion_image_concat {n : ℕ} (s : Finset ℕ) (hs : ∀ i ∈ s, i < n)
    (f : ℕ → Finset (List ℕ)) :
    (s.biUnion fun i ↦ (f i).image fun L ↦ L.concat (n - i)).card = ∑ i ∈ s, (f i).card := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦
      (List.append_cancel_right_eq _ _ _).mp (by simpa only [List.concat_eq_append] using h)
  · intro i₁ hi₁ i₂ hi₂ hne
    refine Finset.disjoint_left.mpr fun K hK₁ hK₂ ↦ ?_
    rcases Finset.mem_image.mp hK₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hK₂ with ⟨_, _, h⟩
    have hlast := congrArg List.getLast? h
    simp only [List.concat_eq_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, Option.some.injEq] at hlast
    have h₁ := hs i₁ hi₁; have h₂ := hs i₂ hi₂; exact hne (by omega)

/-- Solves `Q * f = P` in `R⟦X⟧` using `PowerSeries.invOfUnit Q 1` when `Q` has constant
coefficient `1`. -/
theorem eq_mul_invOfUnit_of_mul_eq {R : Type*} [CommRing R] {Q P f : R⟦X⟧}
    (hQ : PowerSeries.constantCoeff Q = ((1 : Rˣ) : R)) (h : Q * f = P) :
    f = P * PowerSeries.invOfUnit Q 1 := by
  have h' := congrArg (PowerSeries.invOfUnit Q 1 * ·) h
  rw [← mul_assoc, PowerSeries.invOfUnit_mul Q 1 hQ, one_mul, mul_comm] at h'
  exact h'

/-- Solves `(Q : K⟦X⟧) * PowerSeries.mk u = (P : K⟦X⟧)` over a field `K` when `Q.coeff 0 = 1`. -/
theorem mk_eq_coe_mul_inv_of_mul_eq {K : Type*} [Field K]
    {Q P : Polynomial K} {u : ℕ → K} (hQ0 : Q.coeff 0 = 1)
    (h : (Q : K⟦X⟧) * PowerSeries.mk u = (P : K⟦X⟧)) :
    PowerSeries.mk u = (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹ := by
  have hcc : PowerSeries.constantCoeff (Q : K⟦X⟧) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, hQ0]; exact one_ne_zero
  exact (PowerSeries.eq_mul_inv_iff_mul_eq hcc).mpr (by rw [mul_comm, h])

/-- Left-cancels `(1 - PowerSeries.X)` in `R⟦X⟧`. -/
theorem cancel_one_sub_X_of_mul_eq {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (h : (1 - PowerSeries.X : R⟦X⟧) * f = (1 - PowerSeries.X : R⟦X⟧) * g) : f = g := by
  have hcc : PowerSeries.constantCoeff (1 - PowerSeries.X : R⟦X⟧) = ((1 : Rˣ) : R) := by simp
  have h' := congrArg (PowerSeries.invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1 * ·) h
  simpa only [← mul_assoc, PowerSeries.invOfUnit_mul _ 1 hcc, one_mul] using h'

/-- Coefficient formula for `(1 - PowerSeries.X) * PowerSeries.mk u`. -/
theorem coeff_one_sub_X_mul_mk {R : Type*} [CommRing R] (u : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X : R⟦X⟧) * PowerSeries.mk u) =
      if n = 0 then u 0 else u n - u (n - 1) := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
  cases n with
  | zero => rw [← pow_one (PowerSeries.X : R⟦X⟧), PowerSeries.coeff_X_pow_mul']; simp
  | succ m =>
    rw [← pow_one (PowerSeries.X : R⟦X⟧), PowerSeries.coeff_X_pow_mul']; simp

/-- Coefficient formula for `(1 - PowerSeries.X ^ 2) * PowerSeries.mk u`. -/
theorem coeff_one_sub_X_sq_mul_mk {R : Type*} [CommRing R] (u : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ 2 : R⟦X⟧) * PowerSeries.mk u) =
      if n < 2 then u n else u n - u (n - 2) := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  split_ifs with h1 h2 <;> [omega; simp; simp; omega]

/-- Evaluates a single-index Kronecker-delta weighted sum over `Fin d`. -/
theorem sum_fin_ite_mul {d : ℕ} {j : ℕ} (hj : j < d) (c : ℤ) (u : ℕ → ℤ) :
    (∑ i : Fin d, (if (i : ℕ) = j then c else 0) * u i) = c * u j := by
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro i _ hi; simp [show (i : ℕ) ≠ j from fun h ↦ hi (Fin.ext h)]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Degree bound `(1 - Polynomial.X ^ 2).degree < d` for `2 < d`. -/
theorem degree_sub_X_sq_lt (R : Type*) [CommRing R] {d : ℕ} (hd : 2 < d) :
    (1 - Polynomial.X ^ 2 : Polynomial R).degree < (d : ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow,
    ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]

/-- Coercion of `Polynomial.C (2 : R)` into `R⟦X⟧` equals `2`. -/
theorem coe_C_two {R : Type*} [CommRing R] :
    ((Polynomial.C (2 : R) : Polynomial R) : R⟦X⟧) = (2 : R⟦X⟧) := by
  rw [Polynomial.coe_C]; exact map_ofNat PowerSeries.C 2

/-- Identifies `(⟨d, f⟩ : LinearRecurrence ℤ).denomPoly` with `Q` from its reversed coefficients. -/
theorem denomPoly_eq_of_coeffs_eq {d : ℕ} {f : Fin d → ℤ} {Q : Polynomial ℤ}
    (hcoeffs : ∀ i : Fin d, f i = -Q.coeff (d - i)) (hQ0 : Q.coeff 0 = 1)
    (hQd : Q.natDegree ≤ d) :
    (⟨d, f⟩ : LinearRecurrence ℤ).denomPoly = Q := by
  rw [show (⟨d, f⟩ : LinearRecurrence ℤ) = ⟨d, fun i : Fin d ↦ -Q.coeff (d - i)⟩ from by
    congr 1; exact funext hcoeffs]
  exact LinearRecurrence.denomPoly_of_coeff_zero_eq_one hQ0 hQd

/-- Extracts the explicit recurrence step `u (n + d) = ∑ i : Fin d, f i * u (n + i)` from a
polynomial-clearing generating function identity `(Q : ℤ⟦X⟧) * PowerSeries.mk u = (P : ℤ⟦X⟧)`. -/
theorem isSolution_explicit {d : ℕ} {f : Fin d → ℤ} {Q P : Polynomial ℤ} {u : ℕ → ℤ}
    (hcoeffs : ∀ i : Fin d, f i = -Q.coeff (d - i)) (hQ0 : Q.coeff 0 = 1)
    (hQd : Q.natDegree ≤ d) (hPd : P.degree < d)
    (h : (Q : ℤ⟦X⟧) * PowerSeries.mk u = (P : ℤ⟦X⟧)) (n : ℕ) :
    u (n + d) = ∑ i : Fin d, f i * u (n + i) := by
  have hsol := LinearRecurrence.isSolution_of_coe_mul_mk_eq_coe hQ0 hQd hPd h n
  refine hsol.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  dsimp only; rw [← hcoeffs i]

/-! ### Direct pair-counting power series framework for `PairwiseEvenRel R` -/

section PairwiseRelCounts

variable (R : ℕ → ℕ → Prop) [DecidableRel R]

/-- Number of positive integer pairs `(a, b)` with `1 ≤ a`, `1 ≤ b`, `a + b = m`, and `R a b`. -/
def posPairCount (m : ℕ) : ℕ := ((Finset.Ico 1 m).filter fun a ↦ R a (m - a)).card

/-- Definitional unfolding lemma for `posPairCount`. -/
theorem posPairCount_def (m : ℕ) :
    posPairCount R m = ((Finset.Ico 1 m).filter fun a ↦ R a (m - a)).card := rfl

/-- `posPairCount R 0 = 0`. -/
@[simp] theorem posPairCount_zero : posPairCount R 0 = 0 := by simp [posPairCount]

/-- `posPairCount R 1 = 0`. -/
@[simp] theorem posPairCount_one : posPairCount R 1 = 0 := by simp [posPairCount]

/-- Characterization of `posPairCount R m` via length-`2` positive compositions of `m`. -/
theorem posPairCount_eq_card_posCompositionsOfLength (m : ℕ) :
    posPairCount R m = ((posCompositionsOfLength 2 m).filter (PairwiseEvenRel R)).card := by
  rw [posPairCount_def]
  refine Finset.card_bij (fun a _ ↦ [a, m - a]) (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ (List.cons.inj h).1) (fun K hK ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Ico] at ha
    simp only [Finset.mem_filter, mem_posCompositionsOfLength_iff, List.sum_cons, List.sum_nil,
      add_zero, pairwiseEvenRel_cons_cons, pairwiseEvenRel_nil, and_true]
    refine ⟨⟨rfl, fun x hx ↦ ?_, by omega⟩, ha.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega
  · simp only [Finset.mem_filter, mem_posCompositionsOfLength_iff] at hK
    rcases hK with ⟨⟨hlen, hpos, hsum⟩, hrel⟩
    rcases K with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      rw [pairwiseEvenRel_cons_cons] at hrel
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos a (by simp), by
        have := hpos b (by simp); omega⟩, by simpa [show m - a = b by omega] using hrel.1⟩,
        by simp [show m - a = b by omega]⟩
    · simp at hlen

/-- Characterization of `posPairCount R m` as a filtered product over `Finset.Icc 1 m`. -/
theorem posPairCount_eq_card_product (m : ℕ) :
    posPairCount R m =
      ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter fun p ↦ p.1 + p.2 = m ∧ R p.1 p.2).card := by
  rw [posPairCount_def]
  refine Finset.card_bij (fun a _ ↦ (a, m - a)) (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1) (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Ico] at ha
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨ha.1.1, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, ha.2⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨ha1, _⟩, ⟨_, _⟩⟩, hsum, hR⟩
    exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha1, by omega⟩,
      by simpa [show m - p.1 = p.2 by omega] using hR⟩,
      Prod.ext rfl (show m - p.1 = p.2 by omega)⟩

/-- Number of even-length positive compositions of `n` satisfying `PairwiseEvenRel R`. -/
def evenPairwiseCount (n : ℕ) : ℕ :=
  ((posCompositions n).filter fun K ↦ PairwiseEvenRel R K ∧ K.length % 2 = 0).card

/-- Number of odd-length positive compositions of `n` satisfying `PairwiseEvenRel R`. -/
def oddPairwiseCount (n : ℕ) : ℕ :=
  ((posCompositions n).filter fun K ↦ PairwiseEvenRel R K ∧ K.length % 2 = 1).card

/-- Number of positive compositions of `n` satisfying `PairwiseEvenRel R`. -/
def pairwiseCount (n : ℕ) : ℕ := ((posCompositions n).filter (PairwiseEvenRel R)).card

/-- Definitional unfolding lemma for `evenPairwiseCount`. -/
theorem evenPairwiseCount_def (n : ℕ) :
    evenPairwiseCount R n =
      ((posCompositions n).filter fun K ↦ PairwiseEvenRel R K ∧ K.length % 2 = 0).card := rfl

/-- Definitional unfolding lemma for `oddPairwiseCount`. -/
theorem oddPairwiseCount_def (n : ℕ) :
    oddPairwiseCount R n =
      ((posCompositions n).filter fun K ↦ PairwiseEvenRel R K ∧ K.length % 2 = 1).card := rfl

/-- Definitional unfolding lemma for `pairwiseCount`. -/
theorem pairwiseCount_def (n : ℕ) :
    pairwiseCount R n = ((posCompositions n).filter (PairwiseEvenRel R)).card := rfl

/-- `evenPairwiseCount R 0 = 1`. -/
@[simp] theorem evenPairwiseCount_zero : evenPairwiseCount R 0 = 1 := by
  simp [evenPairwiseCount, Finset.filter_singleton]

/-- `oddPairwiseCount R 0 = 0`. -/
@[simp] theorem oddPairwiseCount_zero : oddPairwiseCount R 0 = 0 := by
  simp [oddPairwiseCount, Finset.filter_singleton]

/-- `pairwiseCount R 0 = 1`. -/
@[simp] theorem pairwiseCount_zero : pairwiseCount R 0 = 1 := by
  simp [pairwiseCount, Finset.filter_singleton]

/-- Parity split `pairwiseCount R n = oddPairwiseCount R n + evenPairwiseCount R n`. -/
theorem pairwiseCount_eq_odd_add_even (n : ℕ) :
    pairwiseCount R n = oddPairwiseCount R n + evenPairwiseCount R n := by
  rw [pairwiseCount_def, oddPairwiseCount_def, evenPairwiseCount_def]
  have hpart : (posCompositions n).filter (PairwiseEvenRel R) =
      ((posCompositions n).filter fun K ↦ PairwiseEvenRel R K ∧ K.length % 2 = 1) ∪
        ((posCompositions n).filter fun K ↦ PairwiseEvenRel R K ∧ K.length % 2 = 0) := by
    ext K; simp only [Finset.mem_filter, Finset.mem_union]
    rcases Nat.mod_two_eq_zero_or_one K.length with h | h <;> simp [h]
  rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun K h₁ h₂ ↦ by
    simp only [Finset.mem_filter] at h₁ h₂; omega)]

/-- First-pair recurrence for even-length compositions satisfying `PairwiseEvenRel R`. -/
theorem evenPairwiseCount_of_pos {n : ℕ} (hn : 1 ≤ n) :
    evenPairwiseCount R n =
      ∑ m ∈ Finset.Icc 1 n, posPairCount R m * evenPairwiseCount R (n - m) := by
  let evenSet : ℕ → Finset (List ℕ) := fun k ↦
    (posCompositions k).filter fun K ↦ PairwiseEvenRel R K ∧ K.length % 2 = 0
  have hpart : evenSet n = (Finset.Icc 1 n).biUnion fun m ↦
      ((Finset.Ico 1 m).filter fun a ↦ R a (m - a)).biUnion fun a ↦
        (evenSet (n - m)).image fun L ↦ a :: (m - a) :: L := by
    ext K; simp only [evenSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_Ico, Finset.mem_image, mem_posCompositions_iff]
    constructor
    · rintro ⟨⟨hpos, hsum⟩, hrel, heven⟩
      rcases K with _ | ⟨a, _ | ⟨b, L⟩⟩
      · simp at hsum; omega
      · simp at heven
      · simp only [List.sum_cons, List.length_cons] at hsum heven
        have ha : 1 ≤ a := hpos a (by simp); have hb : 1 ≤ b := hpos b (by simp)
        rw [pairwiseEvenRel_cons_cons] at hrel
        exact ⟨a + b, ⟨by omega, by omega⟩, a, ⟨⟨ha, by omega⟩,
          by simpa [show a + b - a = b by omega] using hrel.1⟩, L,
          ⟨⟨fun x hx ↦ hpos x (by simp [hx]), by omega⟩, hrel.2, by omega⟩,
          by simp [show a + b - a = b by omega]⟩
    · rintro ⟨m, ⟨hm1, hmn⟩, a, ⟨⟨ha1, ham⟩, hR⟩, L, ⟨⟨hLpos, hLsum⟩, hLrel, hLeven⟩, rfl⟩
      refine ⟨⟨fun x hx ↦ ?_, by simp only [List.sum_cons, hLsum]; omega⟩,
        (pairwiseEvenRel_cons_cons R a (m - a) L).mpr ⟨hR, hLrel⟩,
        by simp only [List.length_cons]; omega⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx <;> [exact ha1; omega; exact hLpos x hx]
  rw [evenPairwiseCount_def]; change (evenSet n).card = _
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj (List.cons.inj h).2).2]
      rw [Finset.sum_const, smul_eq_mul, posPairCount_def]; rfl
    · intro a₁ _ a₂ _ hne
      refine Finset.disjoint_left.mpr fun K h₁ h₂ ↦ ?_
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩; exact hne (List.cons.inj h).1.symm
  · intro m₁ _ m₂ _ hne
    refine Finset.disjoint_left.mpr fun K h₁ h₂ ↦ ?_
    rcases Finset.mem_biUnion.mp h₁ with ⟨a₁, ha₁, h₁'⟩
    rcases Finset.mem_biUnion.mp h₂ with ⟨a₂, ha₂, h₂'⟩
    rcases Finset.mem_image.mp h₁' with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂' with ⟨_, _, h⟩
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha₁ ha₂
    have hcons := List.cons.inj h; have hcons2 := List.cons.inj hcons.2; exact hne (by omega)

/-- Last-part summation formula for odd-length compositions satisfying `PairwiseEvenRel R`. -/
theorem oddPairwiseCount_eq_sum_range (n : ℕ) :
    oddPairwiseCount R n = ∑ i ∈ Finset.range n, evenPairwiseCount R i := by
  let evenSet : ℕ → Finset (List ℕ) := fun k ↦
    (posCompositions k).filter fun K ↦ PairwiseEvenRel R K ∧ K.length % 2 = 0
  let oddSet : ℕ → Finset (List ℕ) := fun k ↦
    (posCompositions k).filter fun K ↦ PairwiseEvenRel R K ∧ K.length % 2 = 1
  have hpart : oddSet n = (Finset.range n).biUnion fun i ↦
      (evenSet i).image fun L ↦ L.concat (n - i) := by
    ext K; simp only [oddSet, evenSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, mem_posCompositions_iff]
    constructor
    · rintro ⟨⟨hpos, hsum⟩, hrel, hodd⟩
      rcases List.eq_nil_or_concat K with rfl | ⟨L, b, rfl⟩
      · simp at hodd
      · simp only [List.concat_eq_append, List.sum_append, List.sum_singleton,
          List.length_append, List.length_singleton] at hsum hodd
        have hb : 1 ≤ b := hpos b (by simp); have hLeven : L.length % 2 = 0 := by omega
        rw [pairwiseEvenRel_concat_of_even hLeven b] at hrel
        exact ⟨L.sum, by omega, L, ⟨⟨fun x hx ↦ hpos x (by simp [hx]), rfl⟩, hrel, hLeven⟩,
          by simp [show n - L.sum = b by omega]⟩
    · rintro ⟨i, hi, L, ⟨⟨hLpos, hLsum⟩, hLrel, hLeven⟩, rfl⟩
      refine ⟨⟨fun x hx ↦ ?_, by simp [List.concat_eq_append, hLsum]; omega⟩,
        (pairwiseEvenRel_concat_of_even hLeven (n - i)).mpr hLrel,
        by simp [List.concat_eq_append]; omega⟩
      simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl <;> [exact hLpos x hx; omega]
  rw [oddPairwiseCount_def]; change (oddSet n).card = _
  rw [hpart, card_biUnion_image_concat (Finset.range n) (fun _ hi ↦ Finset.mem_range.mp hi)]; rfl

section PowerSeries

variable {R' : Type*} [CommRing R']

/-- Generating function identity `(1 - P_R) * E_R = 1` for even-length compositions satisfying
`PairwiseEvenRel R`. -/
theorem one_sub_mk_posPairCount_mul_mk_evenPairwiseCount :
    (1 - PowerSeries.mk (fun m ↦ (posPairCount R m : R'))) *
        PowerSeries.mk (fun n ↦ (evenPairwiseCount R n : R')) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (PowerSeries.mk fun m ↦ (posPairCount R m : R')) *
        PowerSeries.coeff j (PowerSeries.mk fun m ↦ (evenPairwiseCount R m : R'))),
    PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    have hIco : Finset.Ico 1 (m + 2) = Finset.Icc 1 (m + 1) := by ext x; simp; omega
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m + 1)), posPairCount_zero, Nat.cast_zero,
      zero_mul, zero_add, hIco, evenPairwiseCount_of_pos R (Nat.succ_pos m)]
    push_cast; exact sub_self _

/-- Generating function relation `(1 - X) * O_R = X * E_R` between odd- and even-length
compositions satisfying `PairwiseEvenRel R`. -/
theorem one_sub_X_mul_mk_oddPairwiseCount :
    (1 - PowerSeries.X : R'⟦X⟧) * PowerSeries.mk (fun n ↦ (oddPairwiseCount R n : R')) =
      PowerSeries.X * PowerSeries.mk (fun n ↦ (evenPairwiseCount R n : R')) := by
  ext n
  rw [coeff_one_sub_X_mul_mk, ← pow_one (PowerSeries.X : R'⟦X⟧), PowerSeries.coeff_X_pow_mul']
  cases n with
  | zero => simp
  | succ m => simp [oddPairwiseCount_eq_sum_range, Finset.sum_range_succ]

/-- Relation `(1 - X) * T_R = E_R` between total and even-length compositions satisfying
`PairwiseEvenRel R`. -/
theorem one_sub_X_mul_mk_pairwiseCount :
    (1 - PowerSeries.X : R'⟦X⟧) * PowerSeries.mk (fun n ↦ (pairwiseCount R n : R')) =
      PowerSeries.mk (fun n ↦ (evenPairwiseCount R n : R')) := by
  have hsplit : PowerSeries.mk (fun n ↦ (pairwiseCount R n : R')) =
      PowerSeries.mk (fun n ↦ (oddPairwiseCount R n : R')) +
        PowerSeries.mk (fun n ↦ (evenPairwiseCount R n : R')) := by
    ext n; simp [pairwiseCount_eq_odd_add_even]
  rw [hsplit, mul_add, one_sub_X_mul_mk_oddPairwiseCount, ← add_mul, add_sub_cancel, one_mul]

/-- Universal generating function identity `(1 - P_R) * (1 - X) * T_R = 1` for compositions
satisfying `PairwiseEvenRel R`. -/
theorem one_sub_mk_posPairCount_mul_one_sub_X_mul_mk_pairwiseCount :
    (1 - PowerSeries.mk (fun m ↦ (posPairCount R m : R'))) * (1 - PowerSeries.X : R'⟦X⟧) *
        PowerSeries.mk (fun n ↦ (pairwiseCount R n : R')) = 1 := by
  rw [mul_assoc, one_sub_X_mul_mk_pairwiseCount, one_sub_mk_posPairCount_mul_mk_evenPairwiseCount]

/-- Polynomial-clearing generating function identity for `evenPairwiseCount R` when
`Q = (1 - X)(1 - X^2)(1 - P_R)`. -/
theorem coe_mul_mk_even_of_pair {Q : Polynomial R'}
    (hQ : (Q : R'⟦X⟧) = (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) -
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) *
        PowerSeries.mk (fun m ↦ (posPairCount R m : R'))) :
    (Q : R'⟦X⟧) * PowerSeries.mk (fun n ↦ (evenPairwiseCount R n : R')) =
      ((1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial R') : R'⟦X⟧) := by
  rw [show (Q : R'⟦X⟧) = ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) *
      (1 - PowerSeries.mk (fun m ↦ (posPairCount R m : R'))) by rw [hQ]; ring,
    mul_assoc, one_sub_mk_posPairCount_mul_mk_evenPairwiseCount, mul_one]
  simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
    Polynomial.coe_pow]; ring

/-- Polynomial-clearing generating function identity for `pairwiseCount R` when
`Q = (1 - X)(1 - X^2)(1 - P_R)`. -/
theorem coe_mul_mk_total_of_pair {Q : Polynomial R'}
    (hQ : (Q : R'⟦X⟧) = (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) -
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) *
        PowerSeries.mk (fun m ↦ (posPairCount R m : R'))) :
    (Q : R'⟦X⟧) * PowerSeries.mk (fun n ↦ (pairwiseCount R n : R')) =
      ((1 - Polynomial.X ^ 2 : Polynomial R') : R'⟦X⟧) := by
  rw [show (Q : R'⟦X⟧) = (1 - PowerSeries.X ^ 2) *
      ((1 - PowerSeries.mk (fun m ↦ (posPairCount R m : R'))) * (1 - PowerSeries.X)) by
        rw [hQ]; ring,
    mul_assoc, one_sub_mk_posPairCount_mul_one_sub_X_mul_mk_pairwiseCount, mul_one]; simp

/-- Polynomial-clearing generating function identity for `oddPairwiseCount R` when
`Q = (1 - X)(1 - X^2)(1 - P_R)`. -/
theorem coe_mul_mk_odd_of_pair {Q : Polynomial R'}
    (hQ : (Q : R'⟦X⟧) = (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) -
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) *
        PowerSeries.mk (fun m ↦ (posPairCount R m : R'))) :
    (Q : R'⟦X⟧) * PowerSeries.mk (fun n ↦ (oddPairwiseCount R n : R')) =
      ((Polynomial.X - Polynomial.X ^ 3 : Polynomial R') : R'⟦X⟧) := by
  have hsplit : PowerSeries.mk (fun n ↦ (oddPairwiseCount R n : R')) =
      PowerSeries.mk (fun n ↦ (pairwiseCount R n : R')) -
        PowerSeries.mk (fun n ↦ (evenPairwiseCount R n : R')) := by
    ext n; simp only [map_sub, PowerSeries.coeff_mk]
    rw [pairwiseCount_eq_odd_add_even R n, Nat.cast_add, add_sub_cancel_right]
  rw [hsplit, mul_sub, coe_mul_mk_total_of_pair R hQ, coe_mul_mk_even_of_pair R hQ]
  simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
    Polynomial.coe_pow]; ring

end PowerSeries

end PairwiseRelCounts

/-! ### Identification with `caLowerCount` and `caUpperCount` -/

/-- Identifies `caLowerCount k n` with `pairwiseCount (diffGe k) n`. -/
theorem caLowerCount_eq_pairwiseCount (k n : ℕ) :
    caLowerCount k n = pairwiseCount (diffGe k) n :=
  caLowerCount_eq_card_posCompositions_filter k n

/-- Identifies `caLowerEvenCount k n` with `evenPairwiseCount (diffGe k) n`. -/
theorem caLowerEvenCount_eq_evenPairwiseCount (k n : ℕ) :
    caLowerEvenCount k n = evenPairwiseCount (diffGe k) n :=
  caLowerEvenCount_eq_card_posCompositions_filter k n

/-- Identifies `caLowerOddCount k n` with `oddPairwiseCount (diffGe k) n`. -/
theorem caLowerOddCount_eq_oddPairwiseCount (k n : ℕ) :
    caLowerOddCount k n = oddPairwiseCount (diffGe k) n :=
  caLowerOddCount_eq_card_posCompositions_filter k n

/-- Identifies `caUpperCount k n` with `pairwiseCount (diffLe k) n`. -/
theorem caUpperCount_eq_pairwiseCount (k n : ℕ) :
    caUpperCount k n = pairwiseCount (diffLe k) n :=
  caUpperCount_eq_card_posCompositions_filter k n

/-- Identifies `caUpperEvenCount k n` with `evenPairwiseCount (diffLe k) n`. -/
theorem caUpperEvenCount_eq_evenPairwiseCount (k n : ℕ) :
    caUpperEvenCount k n = evenPairwiseCount (diffLe k) n :=
  caUpperEvenCount_eq_card_posCompositions_filter k n

/-- Identifies `caUpperOddCount k n` with `oddPairwiseCount (diffLe k) n`. -/
theorem caUpperOddCount_eq_oddPairwiseCount (k n : ℕ) :
    caUpperOddCount k n = oddPairwiseCount (diffLe k) n :=
  caUpperOddCount_eq_card_posCompositions_filter k n

end Papers.arxiv_2512_12354
