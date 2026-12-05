module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Ramaharo, "The bracket polynomial of
   the Celtic link shadow $CK_4^{2n}$", arXiv:2508.10410, https://arxiv.org/abs/2508.10410.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10410.ShadowBracket
public import TauCeti.KnotTheory.PDCode.VertexResolution
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.OrderOfElement

/-!
# The Celtic Link Shadow $CK_4^{2n}$ and Its Recursive Bracket Identities

Formalization of Sections 3.1--3.3 (through Remark 3.6) of Franck Ramaharo, *The bracket polynomial
of the Celtic link shadow $CK_4^{2n}$* (`arXiv:2508.10410`). On `TauCeti.PDCode`, we construct the
barrier-free Celtic link shadow $\mathit{CK}_4^{2(n+1)}$ (`celticShadow n` with $3n + 1$ crossings)
and its smoothings $H_i^j$ (`slotSmoothing true`) and $V_i^j$ (`slotSmoothing false`), and prove
the diagrammatic reductions, matrix-form recurrence, $m$-foil formulas, and $\mathcal{D}_2$ orbits.

## Main definitions
* `Papers.arxiv_2508_10410.celticShadow`: barrier-free Celtic link shadow
  $\mathit{CK}_4^{2(n+1)}$.
* `Papers.arxiv_2508_10410.h2Celtic`, `Papers.arxiv_2508_10410.v21Celtic`: single-crossing
  smoothings $H_2^{2n+1} \mathit{CK}_4^{2(n+1)}$ and $V_2^{2n+1} \mathit{CK}_4^{2(n+1)}$.
* `Papers.arxiv_2508_10410.hCeltic`, `Papers.arxiv_2508_10410.vvCeltic`,
  `Papers.arxiv_2508_10410.hhvCeltic`, `Papers.arxiv_2508_10410.vhvCeltic`: multi-smoothed
  Celtic diagrams of Lemma 3.2.
* `Papers.arxiv_2508_10410.foilPDCode`: $m$-foil shadow $F_m$ of the $(2, m)$-torus link.
* `Papers.arxiv_2508_10410.CelticD2`, `Papers.arxiv_2508_10410.Celtic6SingleComp`: dihedral
  group $\mathcal{D}_2$ acting on the 15 single-component configurations of $\mathit{CK}_4^6$.

## Main results
* `Papers.arxiv_2508_10410.shadowBracket_celticShadow_zero`,
  `Papers.arxiv_2508_10410.shadowBracket_v21Celtic_zero`: base cases `\label{eq:Rec2}`,
  `\label{eq:Rec3}`.
* `Papers.arxiv_2508_10410.shadowBracket_hCeltic_succ`,
  `Papers.arxiv_2508_10410.shadowBracket_vvCeltic_succ`,
  `Papers.arxiv_2508_10410.shadowBracket_hhvCeltic_succ`,
  `Papers.arxiv_2508_10410.shadowBracket_vhvCeltic_succ`: Lemma 3.2
  (`\label{eq:R1}`--`\label{eq:R4}`).
* `Papers.arxiv_2508_10410.shadowBracket_celticShadow_succ`,
  `Papers.arxiv_2508_10410.shadowBracket_v21Celtic_succ`: Lemma 3.3.
* `Papers.arxiv_2508_10410.shadowBracket_foilPDCode`,
  `Papers.arxiv_2508_10410.shadowBracket_celticShadow_one`,
  `Papers.arxiv_2508_10410.shadowBracket_celticShadow_two`: Remark 3.5.
* `Papers.arxiv_2508_10410.celtic6_orbit_count`, `Papers.arxiv_2508_10410.celtic6_orbit_sizes`:
  Remark 3.6 ($\mathcal{D}_2$ decomposition into 6 orbits of sizes `2, 2, 2, 1, 4, 4`).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10410

open TauCeti TauCeti.PDCode Equiv Equiv.Perm

section SkeinReduction

/-- Resolving crossing `c` splits `shadowBracketAt` into its two smoothings `true` and `false`. -/
theorem shadowBracketAt_eq_resolveCrossing {k : ℕ} {R : Type*} [CommSemiring R]
    (D : PDCode (k + 1)) (c : Fin (k + 1)) (x : R) :
    shadowBracketAt D x =
      shadowBracketAt (D.resolveCrossing c true) x +
        shadowBracketAt (D.resolveCrossing c false) x := by
  rw [shadowBracketAt_def, shadowBracketAt_def, shadowBracketAt_def,
    ← (Fin.insertNthEquiv (fun _ ↦ Bool) c).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.insertNthEquiv_apply, stateLoopCount_insertNth]

/-- Resolving crossing `c` splits `shadowBracket` into its two smoothings `true` and `false`. -/
theorem shadowBracket_eq_resolveCrossing {k : ℕ} (D : PDCode (k + 1)) (c : Fin (k + 1)) :
    shadowBracket D =
      shadowBracket (D.resolveCrossing c true) + shadowBracket (D.resolveCrossing c false) := by
  rw [shadowBracket_def, shadowBracket_def, shadowBracket_def,
    ← shadowBracketAt_def, ← shadowBracketAt_def, ← shadowBracketAt_def]
  exact shadowBracketAt_eq_resolveCrossing D c Polynomial.X

/-- Kernel-computable slot smoothing matching `TauCeti.PDCode.slotSmoothing`. -/
def celticSlotSmooth (b : Bool) (u : Fin 4) : Fin 4 :=
  if b then
    if u.val = 0 then 1 else if u.val = 1 then 0 else if u.val = 2 then 3 else 2
  else
    if u.val = 0 then 3 else if u.val = 1 then 2 else if u.val = 2 then 1 else 0

theorem celticSlotSmooth_def (b : Bool) (u : Fin 4) :
    celticSlotSmooth b u =
      if b then
        if u.val = 0 then 1 else if u.val = 1 then 0 else if u.val = 2 then 3 else 2
      else
        if u.val = 0 then 3 else if u.val = 1 then 2 else if u.val = 2 then 1 else 0 := rfl

theorem celticSlotSmooth_eq (b : Bool) (u : Fin 4) :
    celticSlotSmooth b u = slotSmoothing b u := by
  cases b <;> fin_cases u <;>
    simp only [celticSlotSmooth, slotSmoothing_true, slotSmoothing_false, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue, coe_mul, Function.comp_apply, swap_apply_def] <;>
    decide

/-- When `c` has `overPair c = true`, a `1–2` self-loop, and slots `0, 3` not paired, resolving `c`
with `false` agrees with resolving `c` with `true` plus one extra crossing-free circle. -/
theorem resolveCrossing_false_of_selfLoop {k : ℕ} (D : PDCode (k + 1)) (c : Fin (k + 1))
    (ho : D.overPair c = true) (h12 : D.edgePair.val (D.crossing c 1) = D.crossing c 2)
    (h03 : D.edgePair.val (D.crossing c 0) ≠ D.crossing c 3) :
    D.resolveCrossing c false =
      { D.resolveCrossing c true with
        crossinglessComponentCount :=
          (D.resolveCrossing c true).crossinglessComponentCount + 1 } := by
  have h21 : D.edgePair.val (D.crossing c 2) = D.crossing c 1 := D.edgePair.apply_eq_of_apply_eq h12
  have hne : ∀ (a b : Fin 4), (a = 0 ∨ a = 3) → (b = 1 ∨ b = 2) →
      D.edgePair.val (D.crossing c a) ≠ D.crossing c b := fun a b ha hb h ↦ by
    have h' := D.edgePair.apply_eq_of_apply_eq h
    rcases hb with rfl | rfl
    · rw [h12] at h'; have h2 := (D.crossing_eq_crossing_iff.mp h').2
      rcases ha with rfl | rfl <;> cases h2
    · rw [h21] at h'; have h1 := (D.crossing_eq_crossing_iff.mp h').2
      rcases ha with rfl | rfl <;> cases h1
  have hside : ∀ (i : Fin k) (s m m' a : Fin 4),
      (m = 0 ∧ m' = 2 ∧ a = 3) ∨ (m = 3 ∧ m' = 1 ∧ a = 0) →
      D.edgePair.val (D.crossing (c.succAbove i) s) = D.crossing c m →
      (D.resolveCrossing c false).edgePair.val ((D.resolveCrossing c false).crossing i s) =
        (D.resolveCrossing c true).edgePair.val ((D.resolveCrossing c true).crossing i s) := by
    intro i s m m' a hma hy'
    rw [crossing_resolveCrossing, crossing_resolveCrossing]
    obtain ⟨u, hu⟩ := D.edgePair.val.surjective (D.crossing c a)
    obtain ⟨w, rfl⟩ := D.halfEdge.surjective u
    obtain ⟨⟨l', r⟩, rfl⟩ := (crossingSlotEquiv (k + 1)).surjective w
    rw [← crossing_apply] at hu; have hu' := D.edgePair.apply_eq_of_apply_eq hu
    rcases eq_or_ne l' c with rfl | hlc
    · rcases hma with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · fin_cases r
        · exact False.elim (h03 hu)
        · exact False.elim (hne 3 1 (.inr rfl) (.inl rfl) hu')
        · exact False.elim (hne 3 2 (.inr rfl) (.inr rfl) hu')
        · exact False.elim (D.edgePair.apply_ne _ hu')
      · fin_cases r
        · exact False.elim (D.edgePair.apply_ne _ hu')
        · exact False.elim (hne 0 1 (.inl rfl) (.inl rfl) hu')
        · exact False.elim (hne 0 2 (.inl rfl) (.inr rfl) hu')
        · exact False.elim (h03 hu')
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hlc
      rcases hma with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice
            c true (m := 0) (m' := 2)
            hy' (by simp only [ho, ← celticSlotSmooth_eq]; exact h12)
            (by simp only [ho, ← celticSlotSmooth_eq]; exact hu'),
          D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c false (m := 0)
            hy' (by simp only [ho, ← celticSlotSmooth_eq]; exact hu')]
      · rw [D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice
            c true (m := 3) (m' := 1)
            hy' (by simp only [ho, ← celticSlotSmooth_eq]; exact h21)
            (by simp only [ho, ← celticSlotSmooth_eq]; exact hu'),
          D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c false (m := 3)
            hy' (by simp only [ho, ← celticSlotSmooth_eq]; exact hu')]
  apply PDCode.ext
  · simp only [resolveCrossing_halfEdge]
  · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv k).surjective x
    obtain ⟨y, hy⟩ := D.edgePair.val.surjective (D.crossing (c.succAbove i) s)
    obtain ⟨z, rfl⟩ := D.halfEdge.surjective y
    obtain ⟨⟨j', t⟩, rfl⟩ := (crossingSlotEquiv (k + 1)).surjective z
    rw [← crossing_apply] at hy; have hy' := D.edgePair.apply_eq_of_apply_eq hy
    rcases eq_or_ne j' c with rfl | hjc
    · fin_cases t <;> dsimp at hy hy'
      · nth_rw 1 [← D.crossing_resolveCrossing j' false]
        nth_rw 1 [← D.crossing_resolveCrossing j' true]
        exact hside i s 0 2 3 (.inl ⟨rfl, rfl, rfl⟩) hy'
      · rw [h12, D.crossing_eq_crossing_iff] at hy
        exact False.elim (Fin.succAbove_ne j' i hy.1.symm)
      · rw [h21, D.crossing_eq_crossing_iff] at hy
        exact False.elim (Fin.succAbove_ne j' i hy.1.symm)
      · nth_rw 1 [← D.crossing_resolveCrossing j' false]
        nth_rw 1 [← D.crossing_resolveCrossing j' true]
        exact hside i s 3 1 0 (.inr ⟨rfl, rfl, rfl⟩) hy'
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hjc
      rw [D.resolveCrossing_edgePair_val_of_edgePair_val_eq c true hy',
        D.resolveCrossing_edgePair_val_of_edgePair_val_eq c false hy']
  · rw [resolveCrossing_crossinglessComponentCount, resolveCrossing_crossinglessComponentCount,
      detachedCircleCount_eq, detachedCircleCount_eq]
    have hs_t0 : slotSmoothing (bif true then D.overPair c else !D.overPair c) 0 = 1 := by
      simp only [Bool.cond_true, ho, ← celticSlotSmooth_eq]; decide
    have hs_t2 : slotSmoothing (bif true then D.overPair c else !D.overPair c) 2 = 3 := by
      simp only [Bool.cond_true, ho, ← celticSlotSmooth_eq]; decide
    have hs_f0 : slotSmoothing (bif false then D.overPair c else !D.overPair c) 0 = 3 := by
      simp only [Bool.cond_false, ho, Bool.not_true, ← celticSlotSmooth_eq]; decide
    have hs_f2 : slotSmoothing (bif false then D.overPair c else !D.overPair c) 2 = 1 := by
      simp only [Bool.cond_false, ho, Bool.not_true, ← celticSlotSmooth_eq]; decide
    have h13 : D.crossing c 1 ≠ D.crossing c 3 := by
      rw [ne_eq, D.crossing_eq_crossing_iff]; intro h; exact absurd h.2 (by decide)
    have h10 : D.crossing c 1 ≠ D.crossing c 0 := by
      rw [ne_eq, D.crossing_eq_crossing_iff]; intro h; exact absurd h.2 (by decide)
    simp only [hs_t0, hs_t2, hs_f0, hs_f2, h12, h21, h03, h13, h10,
      hne 0 1 (.inl rfl) (.inl rfl), false_and, and_false, or_false, ↓reduceIte]
  · funext i; simp only [resolveCrossing_overPair]

/-- Smoothing a `1–2` self-loop crossing multiplies `shadowBracket` by `X + 1`. -/
theorem shadowBracket_eq_mul_resolveCrossing_of_selfLoop {k : ℕ} (D : PDCode (k + 1))
    (c : Fin (k + 1)) (ho : D.overPair c = true)
    (h12 : D.edgePair.val (D.crossing c 1) = D.crossing c 2)
    (h03 : D.edgePair.val (D.crossing c 0) ≠ D.crossing c 3) :
    shadowBracket D = (Polynomial.X + 1) * shadowBracket (D.resolveCrossing c true) := by
  have hcode := resolveCrossing_false_of_selfLoop D c ho h12 h03
  let D' : PDCode k :=
    { D.resolveCrossing c true with
      crossinglessComponentCount := (D.resolveCrossing c true).crossinglessComponentCount + 1 }
  have hsc : ∀ s : Fin k → Bool,
      D'.smoothingChoice s = (D.resolveCrossing c true).smoothingChoice s := fun s ↦ by
    funext i
    cases hs : s i
    · rw [smoothingChoice_of_false D' hs, smoothingChoice_of_false _ hs]
    · rw [smoothingChoice_of_true D' hs, smoothingChoice_of_true _ hs]
  have hst : ∀ b : Fin k → Bool,
      D'.smoothingTurn b = (D.resolveCrossing c true).smoothingTurn b := fun b ↦ by
    ext x
    obtain ⟨w, rfl⟩ := (D.resolveCrossing c true).halfEdge.surjective x
    obtain ⟨⟨i, u⟩, rfl⟩ := (crossingSlotEquiv k).surjective w
    rw [smoothingTurn_crossing, smoothingTurn_crossing, crossing_apply, crossing_apply]
  have hbr : shadowBracket (D.resolveCrossing c false) =
      Polynomial.X * shadowBracket (D.resolveCrossing c true) := by
    rw [hcode]; change shadowBracket D' = _
    rw [shadowBracket_def, shadowBracket_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [stateLoopCount_def, statePerm_def, hsc, hst, D', pow_add, pow_one, mul_comm,
      mul_assoc]
  rw [shadowBracket_eq_resolveCrossing D c, hbr]; ring

/-- Resolving `Fin.last k` when it carries a `1–2` self-loop and slots `0, 3` connect to
`a₀` and `D.edgePair.val a₀` recovers `D`. -/
theorem resolveLast_of_selfLoop {k : ℕ} (R : PDCode (k + 1)) (D : PDCode k)
    (hR_he : R.halfEdge = 1) (hD_he : D.halfEdge = 1)
    (hR_ov : ∀ i, R.overPair i = true) (hD_ov : ∀ i, D.overPair i = true)
    (hR_cc : R.crossinglessComponentCount = D.crossinglessComponentCount) (a₀ : Fin (4 * k))
    (h12 : R.edgePair.val (crossingSlotEquiv (k + 1) (Fin.last k, 1)) =
      crossingSlotEquiv (k + 1) (Fin.last k, 2))
    (h0 : R.edgePair.val (crossingSlotEquiv (k + 1) (Fin.last k, 0)) =
      crossingSlotEquiv (k + 1) ((Fin.last k).succAbove ((crossingSlotEquiv k).symm a₀).1,
        ((crossingSlotEquiv k).symm a₀).2))
    (h3 : R.edgePair.val (crossingSlotEquiv (k + 1) (Fin.last k, 3)) =
      crossingSlotEquiv (k + 1) ((Fin.last k).succAbove ((crossingSlotEquiv k).symm
        (D.edgePair.val a₀)).1, ((crossingSlotEquiv k).symm (D.edgePair.val a₀)).2))
    (hrest : ∀ (i : Fin k) (s : Fin 4),
      crossingSlotEquiv k (i, s) ≠ a₀ → crossingSlotEquiv k (i, s) ≠ D.edgePair.val a₀ →
      R.edgePair.val (crossingSlotEquiv (k + 1) ((Fin.last k).succAbove i, s)) =
        crossingSlotEquiv (k + 1) ((Fin.last k).succAbove ((crossingSlotEquiv k).symm
          (D.edgePair.val (crossingSlotEquiv k (i, s)))).1,
          ((crossingSlotEquiv k).symm (D.edgePair.val (crossingSlotEquiv k (i, s)))).2)) :
    R.resolveCrossing (Fin.last k) true = D := by
  let c := Fin.last k
  have hc : ∀ (j : Fin (k + 1)) (t : Fin 4), R.crossing j t = crossingSlotEquiv (k + 1) (j, t) :=
    fun j t ↦ by rw [crossing_apply, hR_he, Perm.one_apply]
  obtain ⟨⟨i₀, s₀⟩, ha₀⟩ := (crossingSlotEquiv k).surjective a₀
  obtain ⟨⟨ie₀, se₀⟩, hea₀⟩ := (crossingSlotEquiv k).surjective (D.edgePair.val a₀)
  have h0' : R.edgePair.val (R.crossing c 0) = R.crossing (c.succAbove i₀) s₀ := by
    rw [hc, hc, h0, ← ha₀, Equiv.symm_apply_apply]
  have h3' : R.edgePair.val (R.crossing c 3) = R.crossing (c.succAbove ie₀) se₀ := by
    rw [hc, hc, h3, ← hea₀, Equiv.symm_apply_apply]
  have h12' : R.edgePair.val (R.crossing c 1) = R.crossing c 2 := by rw [hc, hc]; exact h12
  apply PDCode.ext
  · rw [resolveCrossing_halfEdge]; exact hD_he.symm
  · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv k).surjective x
    by_cases h1 : crossingSlotEquiv k (i, s) = a₀
    · obtain ⟨rfl, rfl⟩ := (crossingSlotEquiv k).injective (h1.trans ha₀.symm)
      rw [R.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice c true (m := 0) (m' := 2)
        (R.edgePair.apply_eq_of_apply_eq h0')
        (by simp only [hR_ov, ← celticSlotSmooth_eq]; exact h12')
        (by simp only [hR_ov, ← celticSlotSmooth_eq]; exact h3'),
        hea₀, ha₀]
    · by_cases h2 : crossingSlotEquiv k (i, s) = D.edgePair.val a₀
      · obtain ⟨rfl, rfl⟩ := (crossingSlotEquiv k).injective (h2.trans hea₀.symm)
        rw [R.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice
            c true (m := 3) (m' := 1)
          (R.edgePair.apply_eq_of_apply_eq h3')
          (by simp only [hR_ov, ← celticSlotSmooth_eq]; exact R.edgePair.apply_eq_of_apply_eq h12')
          (by simp only [hR_ov, ← celticSlotSmooth_eq]; exact h0'), ha₀, hea₀,
          D.edgePair.apply_apply]
      · obtain ⟨⟨j, t⟩, hjt⟩ := (crossingSlotEquiv k).surjective
          (D.edgePair.val (crossingSlotEquiv k (i, s)))
        have hstep :
            (R.resolveCrossing c true).edgePair.val (crossingSlotEquiv k (i, s)) =
              crossingSlotEquiv k (j, t) :=
          R.resolveCrossing_edgePair_val_of_edgePair_val_eq c true
            (by rw [hc, hc, hrest i s h1 h2, ← hjt, Equiv.symm_apply_apply])
        rw [hstep, hjt]
  · rw [resolveCrossing_crossinglessComponentCount, detachedCircleCount_eq, hR_cc]
    have hs0 : slotSmoothing
        (bif true then R.overPair (Fin.last k) else !R.overPair (Fin.last k)) 0 = 1 := by
      simp only [Bool.cond_true, hR_ov, ← celticSlotSmooth_eq]; decide
    have hs2 : slotSmoothing
        (bif true then R.overPair (Fin.last k) else !R.overPair (Fin.last k)) 2 = 3 := by
      simp only [Bool.cond_true, hR_ov, ← celticSlotSmooth_eq]; decide
    have hnot01 : ¬ R.edgePair.val (R.crossing (Fin.last k) 0) =
        R.crossing (Fin.last k) 1 := by
      rw [h0']; intro h; exact Fin.succAbove_ne c i₀ (R.crossing_eq_crossing_iff.mp h).1
    have hnot03 : ¬ R.edgePair.val (R.crossing (Fin.last k) 0) =
        R.crossing (Fin.last k) 3 := by
      rw [h0']; intro h; exact Fin.succAbove_ne c i₀ (R.crossing_eq_crossing_iff.mp h).1
    have hnot23 : ¬ R.edgePair.val (R.crossing (Fin.last k) 2) =
        R.crossing (Fin.last k) 3 := by
      rw [R.edgePair.apply_eq_of_apply_eq h12']
      intro h; exact absurd (R.crossing_eq_crossing_iff.mp h).2 (by decide)
    have hnot20 : ¬ R.edgePair.val (R.crossing (Fin.last k) 2) =
        R.crossing (Fin.last k) 0 := by
      rw [R.edgePair.apply_eq_of_apply_eq h12']
      intro h; exact absurd (R.crossing_eq_crossing_iff.mp h).2 (by decide)
    simp only [hs0, hs2, hnot01, hnot03, hnot23, hnot20, false_and, and_false, or_self,
      ↓reduceIte, add_zero]
  · funext i; simp [hR_ov, hD_ov]

/-- Resolving `Fin.last k` with smoothing `t` when its four slots connect to a `D.edgePair`-closed
4-tuple `a 0 .. a 3` and all other arcs agree with `D` yields
`D.reconnect (a 0) (a (slotSmoothing t 0))`. -/
theorem resolveLast_of_four_arcs {k : ℕ} (R : PDCode (k + 1)) (D : PDCode k) (t : Bool)
    (hR_he : R.halfEdge = 1) (hD_he : D.halfEdge = 1)
    (hR_ov : ∀ i, R.overPair i = true) (hD_ov : ∀ i, D.overPair i = true)
    (hR_cc : R.crossinglessComponentCount = D.crossinglessComponentCount)
    (a : Fin 4 → Fin (4 * k))
    (hclosed : ∀ m : Fin 4, ∃ m' : Fin 4, D.edgePair.val (a m) = a m')
    (ha : ∀ m : Fin 4, R.edgePair.val (crossingSlotEquiv (k + 1) (Fin.last k, m)) =
      crossingSlotEquiv (k + 1) ((Fin.last k).succAbove ((crossingSlotEquiv k).symm (a m)).1,
        ((crossingSlotEquiv k).symm (a m)).2))
    (hrest : ∀ (i : Fin k) (s : Fin 4),
      (∀ m : Fin 4, crossingSlotEquiv k (i, s) ≠ a m) →
      R.edgePair.val (crossingSlotEquiv (k + 1) ((Fin.last k).succAbove i, s)) =
        crossingSlotEquiv (k + 1) ((Fin.last k).succAbove ((crossingSlotEquiv k).symm
          (D.edgePair.val (crossingSlotEquiv k (i, s)))).1,
          ((crossingSlotEquiv k).symm (D.edgePair.val (crossingSlotEquiv k (i, s)))).2))
    (hmatch : ∀ m : Fin 4, a (slotSmoothing t m) =
      (D.reconnect (a 0) (a (slotSmoothing t 0))).edgePair.val (a m)) :
    R.resolveCrossing (Fin.last k) t = D.reconnect (a 0) (a (slotSmoothing t 0)) := by
  let c := Fin.last k
  have hc : ∀ (j : Fin (k + 1)) (u : Fin 4), R.crossing j u = crossingSlotEquiv (k + 1) (j, u) :=
    fun j u ↦ by rw [crossing_apply, hR_he, Perm.one_apply]
  have ha' : ∀ m : Fin 4, R.edgePair.val (R.crossing c m) =
      R.crossing (c.succAbove ((crossingSlotEquiv k).symm (a m)).1)
        ((crossingSlotEquiv k).symm (a m)).2 := fun m ↦ by rw [hc, hc]; exact ha m
  apply PDCode.ext
  · rw [resolveCrossing_halfEdge, reconnect_halfEdge]; exact hD_he.symm
  · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv k).surjective x
    by_cases hm : ∃ m : Fin 4, crossingSlotEquiv k (i, s) = a m
    · obtain ⟨m, hm_eq⟩ := hm
      have his : (i, s) = (crossingSlotEquiv k).symm (a m) := by
        rw [← hm_eq, Equiv.symm_apply_apply]
      have hi : i = ((crossingSlotEquiv k).symm (a m)).1 := congrArg Prod.fst his
      have hs : s = ((crossingSlotEquiv k).symm (a m)).2 := congrArg Prod.snd his
      rw [R.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing c t (m := m)
        (by rw [hi, hs]; exact R.edgePair.apply_eq_of_apply_eq (ha' m))
        (by simpa [hR_ov] using ha' (slotSmoothing t m)),
        show crossingSlotEquiv k (((crossingSlotEquiv k).symm (a (slotSmoothing t m))).1,
          ((crossingSlotEquiv k).symm (a (slotSmoothing t m))).2) = a (slotSmoothing t m) from
            Equiv.apply_symm_apply _ _,
        hmatch m, hm_eq]
    · push Not at hm
      have hme : ∀ m : Fin 4, crossingSlotEquiv k (i, s) ≠ D.edgePair.val (a m) := fun m h ↦ by
        obtain ⟨m', hm'⟩ := hclosed m
        exact hm m' (h.trans hm')
      obtain ⟨⟨j, u⟩, hju⟩ := (crossingSlotEquiv k).surjective
        (D.edgePair.val (crossingSlotEquiv k (i, s)))
      have hne1 : D.edgePair.val (crossingSlotEquiv k (i, s)) ≠ D.edgePair.val (a 0) :=
        fun h ↦ hm 0 (D.edgePair.val.injective h)
      have hne2 : D.edgePair.val (crossingSlotEquiv k (i, s)) ≠ a (slotSmoothing t 0) :=
        fun h ↦ hme (slotSmoothing t 0) (D.edgePair.apply_eq_of_apply_eq h).symm
      have hne3 : crossingSlotEquiv k (i, s) ≠ D.edgePair.val (a 0) := hme 0
      have hne4 : crossingSlotEquiv k (i, s) ≠ a (slotSmoothing t 0) := hm (slotSmoothing t 0)
      have hrec : (D.reconnect (a 0) (a (slotSmoothing t 0))).edgePair.val
          (crossingSlotEquiv k (i, s)) = D.edgePair.val (crossingSlotEquiv k (i, s)) := by
        simp only [reconnect_edgePair_val, permCongr_apply, Equiv.symm_swap,
          Equiv.swap_apply_of_ne_of_ne hne3 hne4,
          Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hstep : (R.resolveCrossing c t).edgePair.val (crossingSlotEquiv k (i, s)) =
          crossingSlotEquiv k (j, u) :=
        R.resolveCrossing_edgePair_val_of_edgePair_val_eq c t
          (by rw [hc, hc, hrest i s hm, ← hju, Equiv.symm_apply_apply])
      rw [hrec, ← hju]
      exact hstep
  · have hno_self : ∀ m u : Fin 4,
        R.edgePair.val (R.crossing (Fin.last k) m) ≠ R.crossing (Fin.last k) u := fun m u h ↦
      Fin.succAbove_ne (Fin.last k) _ ((R.crossing_eq_crossing_iff.mp ((ha' m).symm.trans h)).1)
    rw [resolveCrossing_crossinglessComponentCount, detachedCircleCount_eq, hR_cc,
      reconnect_crossinglessComponentCount]
    simp only [hno_self 0 _, hno_self 2 _, false_and, or_self, ↓reduceIte, add_zero]
  · funext i; simp [hR_ov, hD_ov]

/-- Computable cycle-minimum count for a permutation on `Fin N`, equal to `orbitCount σ`. -/
def permCycleMinCount {N : ℕ} (σ : Perm (Fin N)) : ℕ :=
  (Finset.univ.filter fun x : Fin N ↦ ∀ k : Fin N, x ≤ (σ ^ k.val) x).card

/-- `permCycleMinCount σ` equals `orbitCount σ`. -/
theorem permCycleMinCount_eq_orbitCount {N : ℕ} (σ : Perm (Fin N)) :
    permCycleMinCount σ = orbitCount σ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [permCycleMinCount, orbitCount_def]
  rw [permCycleMinCount, orbitCount_def]
  let f : {x : Fin N // ∀ k : Fin N, x ≤ (σ ^ k.val) x} → Quotient (SameCycle.setoid σ) :=
    fun x ↦ Quotient.mk _ x.1
  have hpigeon : ∀ (x : Fin N) (m : ℕ), ∃ k : Fin N, (σ ^ k.val) x = (σ ^ m) x := by
    intro x m
    induction m with
    | zero => exact ⟨⟨0, hN⟩, rfl⟩
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      by_cases hlt : k.val + 1 < N
      · refine ⟨⟨k.val + 1, hlt⟩, ?_⟩
        rw [pow_succ', Perm.mul_apply, hk, ← Perm.mul_apply, ← pow_succ']
      · have hnotinj : ¬ Function.Injective (fun j : Fin (N + 1) ↦ (σ ^ j.val) x) := by
          intro hinj
          have hc := Fintype.card_le_of_injective _ hinj
          simp at hc
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        obtain ⟨i, j, hij, hne⟩ := hnotinj
        wlog hle : i.val < j.val generalizing i j
        · exact this j i hij.symm hne.symm (by omega)
        have hper : (σ ^ (j.val - i.val)) x = x := by
          apply (σ ^ i.val).injective
          rw [← Perm.mul_apply, ← pow_add, show i.val + (j.val - i.val) = j.val by omega]
          exact hij.symm
        have hjle : j.val ≤ N := Nat.lt_succ_iff.mp j.isLt
        have hklt : k.val < N := k.isLt
        have hk_eq : k.val + 1 = N := by omega
        have hsub_le : j.val - i.val ≤ k.val + 1 := by omega
        have hstep1 : (σ ^ (m + 1)) x = (σ ^ (k.val + 1 - (j.val - i.val))) x := by
          have hk1 : (σ ^ (m + 1)) x = (σ ^ (k.val + 1)) x := by
            rw [pow_succ', Perm.mul_apply, ← hk, pow_succ', Perm.mul_apply]
          rw [hk1]
          nth_rw 1 [← Nat.add_sub_of_le hsub_le]
          rw [Nat.add_comm, pow_add, Perm.mul_apply, hper]
        refine ⟨⟨k.val + 1 - (j.val - i.val), by omega⟩, hstep1.symm⟩
  have hnat_inv : ∀ (x : Fin N) (n : ℕ), ∃ m : ℕ, (σ ^ m) ((σ ^ n) x) = x := by
    intro x n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, rfl⟩
    · have hnotinj : ¬ Function.Injective (fun j : Fin (N + 1) ↦ (σ ^ (j.val * n)) x) := by
        intro hinj
        have hc := Fintype.card_le_of_injective _ hinj
        simp at hc
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨i, j, hij, hne⟩ := hnotinj
      wlog hle : i.val < j.val generalizing i j
      · exact this j i hij.symm hne.symm (by omega)
      have hper : (σ ^ ((j.val - i.val) * n)) x = x := by
        apply (σ ^ (i.val * n)).injective
        rw [← Perm.mul_apply, ← pow_add, ← Nat.add_mul,
          show i.val + (j.val - i.val) = j.val by omega]
        exact hij.symm
      refine ⟨(j.val - i.val) * n - n, ?_⟩
      rw [← Perm.mul_apply, ← pow_add,
        show (j.val - i.val) * n - n + n = (j.val - i.val) * n by
          have : 1 * n ≤ (j.val - i.val) * n := Nat.mul_le_mul_right n (by omega); omega]
      exact hper
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨m, hm⟩ := Quotient.exact hab
      have hex_nat : ∃ n : ℕ, (σ ^ n) a.1 = b.1 := by
        cases m with
        | ofNat n => exact ⟨n, hm⟩
        | negSucc n =>
          rw [zpow_negSucc, Perm.inv_eq_iff_eq] at hm
          obtain ⟨r, hr⟩ := hnat_inv b.1 (n + 1)
          exact ⟨r, by rw [hm, hr]⟩
      obtain ⟨n, hn⟩ := hex_nat
      obtain ⟨k, hk⟩ := hpigeon a.1 n
      obtain ⟨r, hr⟩ := hnat_inv a.1 k.val
      obtain ⟨k', hk'⟩ := hpigeon ((σ ^ k.val) a.1) r
      have hk'' : (σ ^ k'.val) b.1 = a.1 := by
        rw [← hn, ← hk, hk', hr]
      have hba : b.1 ≤ a.1 := by
        have hb := b.2 k'
        rw [hk''] at hb
        exact hb
      have hab' : a.1 ≤ b.1 := by
        have ha := a.2 k
        rw [hk, hn] at ha
        exact ha
      exact Subtype.ext (le_antisymm hab' hba)
    · obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      let S : Finset (Fin N) := Finset.univ.image fun k : Fin N ↦ (σ ^ k.val) y
      have hSne : S.Nonempty := ⟨y, Finset.mem_image.mpr ⟨⟨0, hN⟩, Finset.mem_univ _, by simp⟩⟩
      obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp (S.min'_mem hSne)
      obtain ⟨r₀, hr₀⟩ := hnat_inv y k₀.val
      refine ⟨⟨S.min' hSne, fun k ↦ ?_⟩, Quotient.sound ⟨r₀, ?_⟩⟩
      · conv_rhs => rw [← hk₀]
        rw [← Perm.mul_apply, ← pow_add]
        obtain ⟨k₁, hk₁⟩ := hpigeon y (k.val + k₀.val)
        rw [← hk₁]
        exact S.min'_le _ (Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _, rfl⟩)
      · change (σ ^ r₀) (S.min' hSne) = y
        rw [← hk₀]; exact hr₀
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective f hf_bij)

/-- Computable state loop count matching `PDCode.stateLoopCount`. -/
def computableStateLoopCount {k : ℕ} (D : PDCode k) (s : Fin k → Bool) : ℕ :=
  permCycleMinCount (D.statePerm s) / 2 + D.crossinglessComponentCount

theorem computableStateLoopCount_eq {k : ℕ} (D : PDCode k) (s : Fin k → Bool) :
    computableStateLoopCount D s = D.stateLoopCount s := by
  rw [computableStateLoopCount, permCycleMinCount_eq_orbitCount, stateLoopCount_def]

/-- Slot-level state transition `p ↦ ((ep p).1, celticSlotSmooth (s (ep p).1) (ep p).2)`. -/
def slotStateStep {k : ℕ} (ep : Fin k × Fin 4 → Fin k × Fin 4) (s : Fin k → Bool)
    (p : Fin k × Fin 4) : Fin k × Fin 4 :=
  let q := ep p
  (q.1, celticSlotSmooth (s q.1) q.2)

/-- Purely combinatorial cycle-minimum count on `Fin k × Fin 4`, free of `Equiv` wrappers. -/
def slotOrbitCount {k : ℕ} (ep : Fin k × Fin 4 → Fin k × Fin 4) (s : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin k × Fin 4 ↦
    ∀ n : Fin (4 * k),
      p.2.val + 4 * p.1.val ≤
        (((slotStateStep ep s)^[n.val]) p).2.val +
          4 * (((slotStateStep ep s)^[n.val]) p).1.val).card / 2

theorem slotOrbitCount_def {k : ℕ} (ep : Fin k × Fin 4 → Fin k × Fin 4) (s : Fin k → Bool) :
    slotOrbitCount ep s =
      (Finset.univ.filter fun p : Fin k × Fin 4 ↦
        ∀ n : Fin (4 * k),
          p.2.val + 4 * p.1.val ≤
            (((slotStateStep ep s)^[n.val]) p).2.val +
              4 * (((slotStateStep ep s)^[n.val]) p).1.val).card / 2 := rfl

theorem slotOrbitCount_eq {k : ℕ} (D : PDCode k) (ep : Fin k × Fin 4 → Fin k × Fin 4)
    (hhe : D.halfEdge = 1) (hcc : D.crossinglessComponentCount = 0)
    (hov : ∀ i, D.overPair i = true)
    (hep : ∀ p, D.edgePair.val (crossingSlotEquiv k p) = crossingSlotEquiv k (ep p))
    (s : Fin k → Bool) :
    slotOrbitCount ep s = D.stateLoopCount s := by
  have hstep : ∀ p, D.statePerm s (crossingSlotEquiv k p) =
      crossingSlotEquiv k (slotStateStep ep s p) := fun p ↦ by
    simp only [statePerm_def, Perm.mul_apply, hep]
    have hc : D.halfEdge (crossingSlotEquiv k (ep p)) = crossingSlotEquiv k (ep p) := by
      rw [hhe]; rfl
    conv_lhs => rw [← hc]
    rw [smoothingTurn_crossing, crossing_apply, hhe, Perm.one_apply,
      slotStateStep, celticSlotSmooth_eq]
    cases hs : s (ep p).1
    · rw [smoothingChoice_of_false D hs, hov (ep p).1]; rfl
    · rw [smoothingChoice_of_true D hs, hov (ep p).1]
  have hinj : Function.Injective (slotStateStep ep s) := fun a b hab ↦
    (crossingSlotEquiv k).injective ((D.statePerm s).injective (by rw [hstep, hstep, hab]))
  let σ : Perm (Fin k × Fin 4) :=
    Equiv.ofBijective (slotStateStep ep s) (Finite.injective_iff_bijective.mp hinj)
  have hconj : D.statePerm s = (crossingSlotEquiv k).permCongr σ := by
    ext x; obtain ⟨p, rfl⟩ := (crossingSlotEquiv k).surjective x
    simp [Equiv.permCongr_apply, σ, hstep]
  have hpow : ∀ (n : ℕ) (p : Fin k × Fin 4), ((slotStateStep ep s)^[n]) p = (σ ^ n) p := by
    intro n; induction n with
    | zero => intro p; rfl
    | succ n ih =>
      intro p; rw [Function.iterate_succ_apply, ih, pow_succ, Perm.mul_apply]; rfl
  have hcongr_pow : ∀ (n : ℕ) (p : Fin k × Fin 4),
      ((crossingSlotEquiv k).permCongr σ ^ n) (crossingSlotEquiv k p) =
        crossingSlotEquiv k ((σ ^ n) p) := by
    intro n; induction n with
    | zero => intro p; rfl
    | succ n ih =>
      intro p
      rw [pow_succ', Perm.mul_apply, ih, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        pow_succ', Perm.mul_apply]
  rw [← computableStateLoopCount_eq, computableStateLoopCount, hcc, add_zero, hconj,
    permCycleMinCount, slotOrbitCount]
  refine congrArg (· / 2) ?_
  refine Finset.card_bij (fun p _ ↦ crossingSlotEquiv k p)
    (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ (crossingSlotEquiv k).injective h) (fun x hx ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro n; rw [hcongr_pow, ← hpow, Fin.le_def, crossingSlotEquiv_apply_val,
      crossingSlotEquiv_apply_val]
    exact hp n
  · obtain ⟨p, rfl⟩ := (crossingSlotEquiv k).surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨p, fun n ↦ ?_, rfl⟩
    have hxn := hx n
    rw [hcongr_pow, ← hpow, Fin.le_def, crossingSlotEquiv_apply_val,
      crossingSlotEquiv_apply_val] at hxn
    exact hxn

/-- Evaluating `shadowBracket` on a 1-crossing shadow. -/
theorem shadowBracket_one_crossing (D : PDCode 1) :
    shadowBracket D =
      Polynomial.X ^ D.stateLoopCount (fun _ ↦ true) +
        Polynomial.X ^ D.stateLoopCount (fun _ ↦ false) := by
  rw [shadowBracket_def, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]; rfl

end SkeinReduction

section CelticShadow

/-- Slot-level pairing for $\mathit{CK}_4^2$: `(0, 2) ↔ (0, 3)` and `(0, 1) ↔ (0, 0)`. -/
def celticBaseSlotPair : PerfectMatching (Fin 1 × Fin 4) :=
  PerfectMatching.mk (Equiv.swap (0, 2) (0, 3) * Equiv.swap (0, 1) (0, 0)) (by decide) (by decide)

theorem celticBaseSlotPair_def :
    celticBaseSlotPair =
      PerfectMatching.mk (Equiv.swap (0, 2) (0, 3) * Equiv.swap (0, 1) (0, 0))
        (by decide) (by decide) := rfl

/-- The 1-crossing barrier-free Celtic link shadow $\mathit{CK}_4^2$. -/
def celticBase : PDCode 1 where
  halfEdge := 1
  edgePair := PerfectMatching.congr (crossingSlotEquiv 1) celticBaseSlotPair
  crossinglessComponentCount := 0
  overPair := fun _ ↦ true

theorem celticBase_def :
    celticBase =
      { halfEdge := 1
        edgePair := PerfectMatching.congr (crossingSlotEquiv 1) celticBaseSlotPair
        crossinglessComponentCount := 0
        overPair := fun _ ↦ true } := rfl

/-- Cast-free embedding `Fin (4 * k) ⊕ (Fin 3 × Fin 4) ≃ Fin (4 * (k + 3))` placing the three new
crossings `T` (`0`), `B` (`1`), and `M` (`2`) after the `k` existing crossings. -/
def celticCellHalfEquiv (k : ℕ) : Fin (4 * k) ⊕ (Fin 3 × Fin 4) ≃ Fin (4 * (k + 3)) where
  toFun
    | .inl x => ⟨x.val, by omega⟩
    | .inr (j, s) => ⟨4 * k + 4 * j.val + s.val, by omega⟩
  invFun x :=
    if h : x.val < 4 * k then .inl ⟨x.val, h⟩
    else .inr (⟨(x.val - 4 * k) / 4, by omega⟩, ⟨(x.val - 4 * k) % 4, by omega⟩)
  left_inv y := by
    rcases y with x | ⟨j, s⟩
    · simp [x.isLt]
    · have h1 : ¬ 4 * k + 4 * j.val + s.val < 4 * k := by omega
      simp only [h1, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]; omega
  right_inv x := by
    by_cases h : x.val < 4 * k
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte, Fin.ext_iff]; omega

@[simp] theorem celticCellHalfEquiv_inl (k : ℕ) (i : Fin k) (s : Fin 4) :
    celticCellHalfEquiv k (.inl (crossingSlotEquiv k (i, s))) =
      crossingSlotEquiv (k + 3) (Fin.castAdd 3 i, s) := by
  ext; simp [celticCellHalfEquiv, crossingSlotEquiv_apply_val]

@[simp] theorem celticCellHalfEquiv_inr (k : ℕ) (j : Fin 3) (s : Fin 4) :
    celticCellHalfEquiv k (.inr (j, s)) = crossingSlotEquiv (k + 3) (Fin.natAdd k j, s) := by
  ext; simp [celticCellHalfEquiv, crossingSlotEquiv_apply_val]; omega

/-- Raw involutive pairing attaching one 3-crossing Celtic cell (`T = 0`, `B = 1`, `M = 2`) to two
cut half-edges `p₁, p₂ : Fin (4 * k)`. -/
def appendCelticCellFun {k : ℕ} (E : Perm (Fin (4 * k))) (p₁ p₂ : Fin (4 * k)) :
    Fin (4 * k) ⊕ (Fin 3 × Fin 4) → Fin (4 * k) ⊕ (Fin 3 × Fin 4)
  | .inl x =>
    if x = p₁ then .inr (0, 0) else if x = E p₁ then .inr (0, 3)
    else if x = p₂ then .inr (1, 3) else if x = E p₂ then .inr (1, 0) else .inl (E x)
  | .inr (0, 0) => .inl p₁ | .inr (0, 1) => .inr (2, 3)
  | .inr (0, 2) => .inr (2, 2) | .inr (0, 3) => .inl (E p₁)
  | .inr (1, 0) => .inl (E p₂) | .inr (1, 1) => .inr (2, 1)
  | .inr (1, 2) => .inr (2, 0) | .inr (1, 3) => .inl p₂
  | .inr (2, 0) => .inr (1, 2) | .inr (2, 1) => .inr (1, 1)
  | .inr (2, 2) => .inr (0, 2) | .inr (2, 3) => .inr (0, 1)

theorem appendCelticCellFun_def {k : ℕ} (E : Perm (Fin (4 * k))) (p₁ p₂ : Fin (4 * k))
    (y : Fin (4 * k) ⊕ (Fin 3 × Fin 4)) :
    appendCelticCellFun E p₁ p₂ y =
      match y with
      | .inl x =>
        if x = p₁ then .inr (0, 0) else if x = E p₁ then .inr (0, 3)
        else if x = p₂ then .inr (1, 3) else if x = E p₂ then .inr (1, 0) else .inl (E x)
      | .inr (0, 0) => .inl p₁ | .inr (0, 1) => .inr (2, 3)
      | .inr (0, 2) => .inr (2, 2) | .inr (0, 3) => .inl (E p₁)
      | .inr (1, 0) => .inl (E p₂) | .inr (1, 1) => .inr (2, 1)
      | .inr (1, 2) => .inr (2, 0) | .inr (1, 3) => .inl p₂
      | .inr (2, 0) => .inr (1, 2) | .inr (2, 1) => .inr (1, 1)
      | .inr (2, 2) => .inr (0, 2) | .inr (2, 3) => .inr (0, 1) := by
  cases y <;> rfl

theorem appendCelticCellFun_involutive {k : ℕ} (E : PerfectMatching (Fin (4 * k)))
    {p₁ p₂ : Fin (4 * k)} (hp : p₂ ≠ p₁) (hpe : p₂ ≠ E.val p₁) :
    Function.Involutive (appendCelticCellFun E.val p₁ p₂) := by
  have hep₁ := E.apply_ne p₁
  have hep₂₁ : E.val p₂ ≠ p₁ := fun h ↦ hpe (by rw [← h, E.apply_apply])
  have hep₂e : E.val p₂ ≠ E.val p₁ := fun h ↦ hp (E.val.injective h)
  intro y; rcases y with x | ⟨j, s⟩
  · by_cases h1 : x = p₁
    · subst h1; simp [appendCelticCellFun]
    by_cases h2 : x = E.val p₁
    · subst h2; simp [appendCelticCellFun, hep₁]
    by_cases h3 : x = p₂
    · subst h3; simp [appendCelticCellFun, hp, hpe]
    by_cases h4 : x = E.val p₂
    · subst h4; simp [appendCelticCellFun, hep₂₁, hep₂e]
    have he1 : E.val x ≠ p₁ := fun h ↦ h2 (by rw [← h, E.apply_apply])
    have he2 : E.val x ≠ E.val p₁ := fun h ↦ h1 (E.val.injective h)
    have he3 : E.val x ≠ p₂ := fun h ↦ h4 (by rw [← h, E.apply_apply])
    have he4 : E.val x ≠ E.val p₂ := fun h ↦ h3 (E.val.injective h)
    simp [appendCelticCellFun, h1, h2, h3, h4, he1, he2, he3, he4, E.apply_apply]
  · fin_cases j <;> fin_cases s <;> simp [appendCelticCellFun, hep₁, hp, hpe, hep₂₁, hep₂e]

theorem appendCelticCellFun_ne {k : ℕ} (E : PerfectMatching (Fin (4 * k)))
    {p₁ p₂ : Fin (4 * k)} (hp : p₂ ≠ p₁) (hpe : p₂ ≠ E.val p₁)
    (y : Fin (4 * k) ⊕ (Fin 3 × Fin 4)) : appendCelticCellFun E.val p₁ p₂ y ≠ y := by
  have hep₁ := E.apply_ne p₁
  have hep₂₁ : E.val p₂ ≠ p₁ := fun h ↦ hpe (by rw [← h, E.apply_apply])
  have hep₂e : E.val p₂ ≠ E.val p₁ := fun h ↦ hp (E.val.injective h)
  rcases y with x | ⟨j, s⟩
  · by_cases h1 : x = p₁
    · subst h1; simp [appendCelticCellFun]
    by_cases h2 : x = E.val p₁
    · subst h2; simp [appendCelticCellFun, hep₁]
    by_cases h3 : x = p₂
    · subst h3; simp [appendCelticCellFun, hp, hpe]
    by_cases h4 : x = E.val p₂
    · subst h4; simp [appendCelticCellFun, hep₂₁, hep₂e]
    simp [appendCelticCellFun, h1, h2, h3, h4, E.apply_ne x]
  · fin_cases j <;> fin_cases s <;> simp [appendCelticCellFun]

/-- Attach a 3-crossing Celtic cell (`T = k`, `B = k + 1`, `M = k + 2`) to two distinct arcs
`(p₁, D.edgePair.val p₁)` and `(p₂, D.edgePair.val p₂)` of `D : PDCode k`. -/
def appendCelticCell {k : ℕ} (D : PDCode k) (p₁ p₂ : Fin (4 * k))
    (hp : p₂ ≠ p₁) (hpe : p₂ ≠ D.edgePair.val p₁) : PDCode (k + 3) where
  halfEdge := 1
  edgePair := PerfectMatching.congr (celticCellHalfEquiv k)
    (PerfectMatching.mk
      { toFun := appendCelticCellFun D.edgePair.val p₁ p₂
        invFun := appendCelticCellFun D.edgePair.val p₁ p₂
        left_inv := appendCelticCellFun_involutive D.edgePair hp hpe
        right_inv := appendCelticCellFun_involutive D.edgePair hp hpe }
      (appendCelticCellFun_involutive D.edgePair hp hpe)
      (appendCelticCellFun_ne D.edgePair hp hpe))
  crossinglessComponentCount := D.crossinglessComponentCount
  overPair := fun _ ↦ true

theorem appendCelticCell_crossinglessComponentCount {k : ℕ} (D : PDCode k) (p₁ p₂ : Fin (4 * k))
    (hp : p₂ ≠ p₁) (hpe : p₂ ≠ D.edgePair.val p₁) :
    (appendCelticCell D p₁ p₂ hp hpe).crossinglessComponentCount =
      D.crossinglessComponentCount := rfl

theorem appendCelticCell_edgePair_val_apply {k : ℕ} (D : PDCode k) (p₁ p₂ : Fin (4 * k))
    (hp : p₂ ≠ p₁) (hpe : p₂ ≠ D.edgePair.val p₁)
    (x : Fin (4 * k) ⊕ Fin 3 × Fin 4) :
    (appendCelticCell D p₁ p₂ hp hpe).edgePair.val (celticCellHalfEquiv k x) =
      celticCellHalfEquiv k (appendCelticCellFun D.edgePair.val p₁ p₂ x) := by
  simp only [appendCelticCell, PerfectMatching.congr_val_apply_apply]
  exact congrArg (fun σ : Perm _ ↦ celticCellHalfEquiv k (σ x)) (PerfectMatching.val_mk _ _ _)

/-- Right-hand top half-edge `(M_n, 2)` of `celticShadow n`. -/
def celticRightTop (n : ℕ) : Fin (4 * (3 * n + 1)) :=
  crossingSlotEquiv (3 * n + 1) (Fin.last (3 * n), 2)

/-- Right-hand bottom half-edge `(M_n, 1)` of `celticShadow n`. -/
def celticRightBot (n : ℕ) : Fin (4 * (3 * n + 1)) :=
  crossingSlotEquiv (3 * n + 1) (Fin.last (3 * n), 1)

theorem celticRightBot_ne_top (n : ℕ) : celticRightBot n ≠ celticRightTop n := by
  simp [celticRightBot, celticRightTop]

/-- Auxiliary package carrying `celticShadow n` together with the invariant that its rightmost
top and bottom half-edges are not paired with each other. -/
theorem celticBase_right_ne :
    celticRightBot 0 ≠ celticBase.edgePair.val (celticRightTop 0) := by
  intro h
  have hslot : celticBaseSlotPair.val (0, 2) = (0, 3) := by
    rw [celticBaseSlotPair, PerfectMatching.val_mk]; decide
  have heq : celticBase.edgePair.val (celticRightTop 0) = crossingSlotEquiv 1 (0, 3) := by
    change (PerfectMatching.congr (crossingSlotEquiv 1) celticBaseSlotPair).val
      (crossingSlotEquiv 1 (0, 2)) = crossingSlotEquiv 1 (0, 3)
    rw [PerfectMatching.congr_val_apply_apply, hslot]
  have h1 : (celticBase.edgePair.val (celticRightTop 0)).val = 3 := by
    rw [heq, crossingSlotEquiv_apply_val]; rfl
  have h2 : (celticRightBot 0).val = 1 := by
    rw [celticRightBot, crossingSlotEquiv_apply_val]; rfl
  have h3 := congrArg Fin.val h; omega

theorem appendCelticCell_right_ne {n : ℕ} (D : PDCode (3 * n + 1))
    (hD : celticRightBot n ≠ D.edgePair.val (celticRightTop n)) :
    celticRightBot (n + 1) ≠
      (appendCelticCell D (celticRightTop n) (celticRightBot n)
        (celticRightBot_ne_top n) hD).edgePair.val (celticRightTop (n + 1)) := by
  have htop : celticRightTop (n + 1) = celticCellHalfEquiv (3 * n + 1) (.inr (2, 2)) := by
    ext; simp [celticRightTop, celticCellHalfEquiv]; omega
  have hbot : celticRightBot (n + 1) = celticCellHalfEquiv (3 * n + 1) (.inr (2, 1)) := by
    ext; simp [celticRightBot, celticCellHalfEquiv]; omega
  rw [htop, hbot]
  intro h
  have hval : (appendCelticCell D (celticRightTop n) (celticRightBot n)
      (celticRightBot_ne_top n) hD).edgePair.val
      (celticCellHalfEquiv (3 * n + 1) (.inr (2, 2))) =
      celticCellHalfEquiv (3 * n + 1) (.inr (0, 2)) := by
    rw [appendCelticCell_edgePair_val_apply]
    simp [appendCelticCellFun]
  cases (celticCellHalfEquiv (3 * n + 1)).injective (h.trans hval)

/-- Inductive construction of the Celtic link shadow $\mathit{CK}_4^{2n}$ bundled with the
invariant that its right-top and right-bottom boundary endpoints are not paired. -/
def celticShadowAux : (n : ℕ) →
    { D : PDCode (3 * n + 1) // celticRightBot n ≠ D.edgePair.val (celticRightTop n) }
  | 0 => ⟨celticBase, celticBase_right_ne⟩
  | n + 1 =>
      let prev := celticShadowAux n
      ⟨appendCelticCell prev.1 (celticRightTop n) (celticRightBot n)
        (celticRightBot_ne_top n) prev.2, appendCelticCell_right_ne prev.1 prev.2⟩

/-- The barrier-free Celtic link shadow $\mathit{CK}_4^{2(n+1)}$ (`n ≥ 0`, with $3n + 1$
crossings). -/
def celticShadow (n : ℕ) : PDCode (3 * n + 1) := (celticShadowAux n).1

theorem celticShadow_right_ne (n : ℕ) :
    celticRightBot n ≠ (celticShadow n).edgePair.val (celticRightTop n) := (celticShadowAux n).2

@[simp] theorem celticShadow_zero : celticShadow 0 = celticBase := rfl

theorem celticShadow_succ (n : ℕ) :
    celticShadow (n + 1) =
      appendCelticCell (celticShadow n) (celticRightTop n) (celticRightBot n)
        (celticRightBot_ne_top n) (celticShadow_right_ne n) := rfl

@[simp] theorem celticShadow_halfEdge (n : ℕ) : (celticShadow n).halfEdge = 1 := by
  cases n <;> rfl

@[simp] theorem celticShadow_crossinglessComponentCount (n : ℕ) :
    (celticShadow n).crossinglessComponentCount = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [celticShadow_succ]; exact ih

@[simp] theorem celticShadow_overPair (n : ℕ) (i : Fin (3 * n + 1)) :
    (celticShadow n).overPair i = true := by
  cases n <;> rfl

/-- The rightmost middle crossing `M_n` (`Fin.last (3 * n)`) of `celticShadow n`. -/
def celticLastMiddle (n : ℕ) : Fin (3 * n + 1) := Fin.last (3 * n)

theorem celticLastMiddle_def (n : ℕ) : celticLastMiddle n = Fin.last (3 * n) := rfl

/-- Horizontal smoothing $H_2^{2n+1} \mathit{CK}_4^{2(n+1)}$ (`slotSmoothing true` at `M_n`). -/
def h2Celtic (n : ℕ) : PDCode (3 * n) :=
  (celticShadow n).resolveCrossing (celticLastMiddle n) true

theorem h2Celtic_def (n : ℕ) :
    h2Celtic n = (celticShadow n).resolveCrossing (celticLastMiddle n) true := rfl

/-- Vertical smoothing $V_2^{2n+1} \mathit{CK}_4^{2(n+1)}$ (`slotSmoothing false` at `M_n`). -/
def v21Celtic (n : ℕ) : PDCode (3 * n) :=
  (celticShadow n).resolveCrossing (celticLastMiddle n) false

theorem v21Celtic_def (n : ℕ) :
    v21Celtic n = (celticShadow n).resolveCrossing (celticLastMiddle n) false := rfl

/-- Horizontal smoothing `hCeltic` (`hCeltic (n + 1)` is $H_2^{2n+3} \mathit{CK}_4^{2(n+2)}$). -/
def hCeltic (n : ℕ) : PDCode (3 * n) := h2Celtic n

theorem hCeltic_def (n : ℕ) : hCeltic n = h2Celtic n := rfl

/-- Iterated vertical smoothing (`vvCeltic (n + 1)` is
$V_1^{2n+2} V_2^{2n+3} \mathit{CK}_4^{2(n+2)}$ with $3n + 2$ crossings). -/
def vvCeltic : (n : ℕ) → PDCode (3 * n - 1)
  | 0 => { halfEdge := 1, edgePair := PerfectMatching.mk 1 (fun x ↦ x.elim0) (fun x ↦ x.elim0),
           crossinglessComponentCount := 0, overPair := fun i ↦ i.elim0 }
  | n + 1 =>
      (v21Celtic (n + 1)).resolveCrossing
        ⟨3 * n + 1, show 3 * n + 1 < 3 * (n + 1) by omega⟩ false

theorem vvCeltic_succ_eq (n : ℕ) :
    vvCeltic (n + 1) =
      (v21Celtic (n + 1)).resolveCrossing
        ⟨3 * n + 1, show 3 * n + 1 < 3 * (n + 1) by omega⟩ false := rfl

/-- Multi-smoothed diagram (`hhvCeltic (n + 1)` is
$H_3^{2n+2} H_1^{2n+2} V_2^{2n+3} \mathit{CK}_4^{2(n+2)}$ with $3n + 1$ crossings). -/
def hhvCeltic : (n : ℕ) → PDCode (3 * n - 2)
  | 0 => { halfEdge := 1, edgePair := PerfectMatching.mk 1 (fun x ↦ x.elim0) (fun x ↦ x.elim0),
           crossinglessComponentCount := 0, overPair := fun i ↦ i.elim0 }
  | n + 1 =>
      ((v21Celtic (n + 1)).resolveCrossing
        ⟨3 * n + 1, show 3 * n + 1 < 3 * (n + 1) by omega⟩ true).resolveCrossing
        ⟨3 * n + 1, show 3 * n + 1 < 3 * (n + 1) - 1 by omega⟩ true

theorem hhvCeltic_succ_eq (n : ℕ) :
    hhvCeltic (n + 1) =
      ((v21Celtic (n + 1)).resolveCrossing
        ⟨3 * n + 1, show 3 * n + 1 < 3 * (n + 1) by omega⟩ true).resolveCrossing
        ⟨3 * n + 1, show 3 * n + 1 < 3 * (n + 1) - 1 by omega⟩ true := rfl

/-- Multi-smoothed diagram (`vhvCeltic (n + 1)` is
$V_3^{2n+2} H_1^{2n+2} V_2^{2n+3} \mathit{CK}_4^{2(n+2)}$ with $3n + 1$ crossings). -/
def vhvCeltic : (n : ℕ) → PDCode (3 * n - 2)
  | 0 => { halfEdge := 1, edgePair := PerfectMatching.mk 1 (fun x ↦ x.elim0) (fun x ↦ x.elim0),
           crossinglessComponentCount := 0, overPair := fun i ↦ i.elim0 }
  | n + 1 =>
      ((v21Celtic (n + 1)).resolveCrossing
        ⟨3 * n + 1, show 3 * n + 1 < 3 * (n + 1) by omega⟩ true).resolveCrossing
        ⟨3 * n + 1, show 3 * n + 1 < 3 * (n + 1) - 1 by omega⟩ false

theorem vhvCeltic_succ_eq (n : ℕ) :
    vhvCeltic (n + 1) =
      ((v21Celtic (n + 1)).resolveCrossing
        ⟨3 * n + 1, show 3 * n + 1 < 3 * (n + 1) by omega⟩ true).resolveCrossing
        ⟨3 * n + 1, show 3 * n + 1 < 3 * (n + 1) - 1 by omega⟩ false := rfl

end CelticShadow

end Papers.arxiv_2508_10410
