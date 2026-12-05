module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Lawqueen Kanesh, Madhumita
   Kundu, Daniel Lokshtanov, Saket Saurabh, "A Quadratic Vertex Kernel and a Subexponential
   Algorithm for Subset-FAST", arXiv:2503.07208 (v1), https://arxiv.org/abs/2503.07208v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2503_07208.STopologicalOrdering

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.NumberTheory.Bertrand

/-!
# Section 7 (Part I): Chromatic Coding, Monochromatic-SCC Contraction, and Universal Coloring

This module formalizes Section 7.1, the monochromatic-SCC contraction part of Section 7.2, and the
universal coloring family of Section 7 (`main.tex:1594-1686, 1817-1824`) of Jana, Kanesh, Kundu,
Lokshtanov, and Saurabh (`arXiv:2503.07208v1`) under standard Lean axioms:

1. **Chromatic coding**:
   minimum-degree degeneracy ordering and `convexOn_exp` prove `propo_chromatic` (probability
   `≥ (2e)^(-√(m/8))` with `⌈√(8m)⌉` colors) and `obs_goodcoloring` for `$S$-FAS` of size `≤ k`.
2. **Colorful `Subset-FAST` & color observations**:
   `IsColorfulArcSet`, `IsColoredSFeedbackArcSet`, `IsColoredSFeedbackArcSetRev`,
   `IsColoredSubsetFASTYes`, `colorfulSfas`, `IsColorFeasible`, and `$S$-topological ordering`
   preservation between each `T[V_i]` and `T ⊛ F`.
3. **Monochromatic-SCC contraction and `Fin 3` counterexample**:
   `MonoSCC`, `contractedMultiArcSet`, `contractedTerminals`, `contractedResidual`,
   `IsContractedColoredSFAS`, `IsContractedColoredSubsetFASTYes`,
   `not_lem_equi_unguarded_fin_three`, and repaired `lem_equi_of_colorFeasible`.
4. **Universal `(n, k, ⌈2√k⌉)`-coloring families**:
   `exists_universalColoringFamily` of size `≤ 2^(10 √k log(k + 2)) * (Nat.log 2 n + 1)` for all
   `n, k ≥ 1`, plus explicit computable `computeKernelUniversalColoringFamily` using
   `⌈√k⌉ + ⌊k / ⌈√k⌉⌋ ≤ ⌈2√k⌉` colors of size `≤ 2^(40 √k log(k + 2))` on `n' ≤ 30 k^2 + 40 k + 7`.

## Main declarations

- `Papers.arxiv_2503_07208.propo_chromatic`, `Papers.arxiv_2503_07208.obs_goodcoloring`
- `Papers.arxiv_2503_07208.IsColorfulArcSet`,
  `Papers.arxiv_2503_07208.IsColoredSFeedbackArcSet`,
  `Papers.arxiv_2503_07208.IsColoredSubsetFASTYes`, `Papers.arxiv_2503_07208.colorfulSfas`,
  `Papers.arxiv_2503_07208.IsColorFeasible`, `Papers.arxiv_2503_07208.obs_color1`,
  `Papers.arxiv_2503_07208.obs_color2`
- `Papers.arxiv_2503_07208.not_lem_equi_unguarded_fin_three`,
  `Papers.arxiv_2503_07208.lem_equi_of_colorFeasible`
- `Papers.arxiv_2503_07208.exists_universalColoringFamily`,
  `Papers.arxiv_2503_07208.computeKernelUniversalColoringFamily`,
  `Papers.arxiv_2503_07208.computeKernelUniversalColoringFamily_spec`,
  `Papers.arxiv_2503_07208.computeKernelUniversalColoringFamily_kernel_card_bound`

## Source correspondence

- `main.tex` (`arXiv:2503.07208v1`, lines 1594–1686, 1817–1824):
  `\label{propo:chromatic}`, `\label{prop:uni}`.

## Formalization Notes

- For `\label{lem:equi}` (`main.tex:1676-1678`), contracting monochromatic SCCs without self-loops
  requires `IsColorFeasible` (ensured for Yes-instances by `\label{obs:color1}`); otherwise a
  monochromatic `$S$-cycle` collapses to a loopless singleton (`not_lem_equi_unguarded_fin_three`).
-/

@[expose] public section

namespace Papers.arxiv_2503_07208

open Finset Function Relation

/-! ### 1. Degeneracy Ordering and Chromatic Coding (`propo:chromatic`) -/

section ChromaticCoding

/-- The finite set of proper `q`-colorings `c : V → Fin q` of a simple graph `G`. -/
def properColoringFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) : Finset (V → Fin q) :=
  Finset.univ.filter fun c ↦ ∀ u v : V, G.Adj u v → c u ≠ c v

@[simp, grind =] theorem mem_properColoringFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {c : V → Fin q} :
    c ∈ properColoringFinset G q ↔ ∀ u v : V, G.Adj u v → c u ≠ c v := by
  simp [properColoringFinset]

private def twiceEdgesIn {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : ℕ :=
  ∑ u ∈ U, (U.filter (G.Adj u)).card

private lemma twiceEdgesIn_erase {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U : Finset V} {w : V} (hw : w ∈ U) :
    twiceEdgesIn G U = twiceEdgesIn G (U.erase w) + 2 * (U.filter (G.Adj w)).card := by
  unfold twiceEdgesIn
  rw [← Finset.add_sum_erase _ _ hw]
  have hterm : ∀ u ∈ U.erase w, (U.filter (G.Adj u)).card =
      ((U.erase w).filter (G.Adj u)).card + if G.Adj u w then 1 else 0 := by
    intro u _
    by_cases huw : G.Adj u w
    · have hfilt : U.filter (G.Adj u) = insert w ((U.erase w).filter (G.Adj u)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨hxU, hux⟩ ↦ by by_cases h : x = w; exacts [.inl h, .inr ⟨⟨h, hxU⟩, hux⟩],
          fun h ↦ h.elim (fun h ↦ h ▸ ⟨hw, huw⟩) fun ⟨⟨_, hxU⟩, hux⟩ ↦ ⟨hxU, hux⟩⟩
      rw [hfilt, Finset.card_insert_of_notMem (by simp), ite_eq_left_iff.mpr (fun h ↦ absurd huw h)]
    · have hfilt : U.filter (G.Adj u) = (U.erase w).filter (G.Adj u) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hxU, hux⟩ ↦ ⟨⟨fun h ↦ huw (h ▸ hux), hxU⟩, hux⟩,
          fun ⟨⟨_, hxU⟩, hux⟩ ↦ ⟨hxU, hux⟩⟩
      rw [hfilt, ite_eq_right_iff.mpr (fun h ↦ absurd h huw), add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_boole]
  have hsym : ((U.erase w).filter fun u ↦ G.Adj u w).card = (U.filter (G.Adj w)).card := by
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, huU⟩, huw⟩ ↦ ⟨huU, G.adj_symm huw⟩,
      fun ⟨huU, hwu⟩ ↦ ⟨⟨(G.ne_of_adj hwu).symm, huU⟩, G.adj_symm hwu⟩⟩
  rw [Nat.cast_id, hsym]; omega

private lemma exists_backDeg_list_properColoring_ge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    ∀ (k : ℕ) (U : Finset V), U.card = k →
      ∃ ds : List ℕ, ds.length = k ∧ 2 * ds.sum = twiceEdgesIn G U ∧
        (∀ d ∈ ds, d * (d + 1) ≤ twiceEdgesIn G U) ∧
        (ds.map fun d ↦ q - d).prod ≤
          ((Finset.univ : Finset (U → Fin q)).filter
            fun c ↦ ∀ u v : U, G.Adj u.1 v.1 → c u ≠ c v).card := by
  intro k; induction k with
  | zero =>
    intro U hU
    have hUempty : U = ∅ := Finset.card_eq_zero.mp hU
    subst hUempty
    exact ⟨[], rfl, by simp [twiceEdgesIn], by simp, by simp⟩
  | succ k ih =>
    intro U hU
    obtain ⟨w, hwU, hwmin⟩ := U.exists_min_image (fun u ↦ (U.filter (G.Adj u)).card)
      (Finset.card_pos.mp (by omega))
    let d := (U.filter (G.Adj w)).card
    obtain ⟨ds, hlen, hsum, hbound, hcol⟩ :=
      ih (U.erase w) (by rw [Finset.card_erase_of_mem hwU, hU]; omega)
    have htwice := twiceEdgesIn_erase G hwU
    have hd_lt : d < U.card := by
      have hsub : U.filter (G.Adj w) ⊆ U.erase w := fun x hx ↦
        Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hx).2).symm,
          (Finset.mem_filter.mp hx).1⟩
      have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hwU] at this; omega
    have hd_sq : d * (d + 1) ≤ twiceEdgesIn G U :=
      (Nat.mul_le_mul_left d hd_lt).trans (by
        rw [show d * U.card = ∑ _u ∈ U, d by simp [mul_comm]]
        exact Finset.sum_le_sum fun u hu ↦ hwmin u hu)
    refine ⟨d :: ds, by simp [hlen], by simp [htwice, ← hsum]; omega,
      fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hd_sq) fun hx' ↦
        (hbound x hx').trans (by omega), ?_⟩
    simp only [List.map_cons, List.prod_cons]
    let P' : Finset ((U.erase w) → Fin q) := Finset.univ.filter
      fun c ↦ ∀ u v : U.erase w, G.Adj u.1 v.1 → c u ≠ c v
    let P : Finset (U → Fin q) := Finset.univ.filter
      fun c ↦ ∀ u v : U, G.Adj u.1 v.1 → c u ≠ c v
    let res : (U → Fin q) → ((U.erase w) → Fin q) := fun c u ↦ c ⟨u.1, Finset.mem_of_mem_erase u.2⟩
    have hmap : ∀ c ∈ P, res c ∈ P' := fun c hc ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun u v huv ↦ (Finset.mem_filter.mp hc).2
        ⟨u.1, Finset.mem_of_mem_erase u.2⟩ ⟨v.1, Finset.mem_of_mem_erase v.2⟩ huv⟩
    have hfib : ∀ c' ∈ P', q - d ≤ (P.filter fun c ↦ res c = c').card := by
      intro c' hc'
      let nbrs : Finset (U.erase w) := Finset.univ.filter fun u ↦ G.Adj u.1 w
      have hused_le : (nbrs.image c').card ≤ d :=
        Finset.card_image_le.trans (show nbrs.card = d from Finset.card_bij (fun u _ ↦ u.1)
          (fun u hu ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_of_mem_erase u.2, G.adj_symm (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hx).2).symm,
            (Finset.mem_filter.mp hx).1⟩⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, G.adj_symm (Finset.mem_filter.mp hx).2⟩, rfl⟩)).le
      have havail : q - d ≤ (Finset.univ \ nbrs.image c').card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      let extCol : Fin q → (U → Fin q) := fun a u ↦
        if huw : u.1 = w then a else c' ⟨u.1, Finset.mem_erase.mpr ⟨huw, u.2⟩⟩
      refine havail.trans (Finset.card_le_card_of_injOn extCol ?_ fun a₁ _ a₂ _ heq ↦ by
        simpa [extCol] using congrFun heq ⟨w, hwU⟩)
      intro a ha
      have ha_not : ∀ u : U.erase w, G.Adj u.1 w → c' u ≠ a := fun u hu hcu ↦
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).2
          (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, hcu⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv ↦ ?_⟩,
        funext fun u ↦ by simp only [res, extCol, Finset.ne_of_mem_erase u.2, ↓reduceDIte]⟩
      by_cases huw : u.1 = w
      · have hvw : v.1 ≠ w := fun h ↦ G.ne_of_adj huv (huw.trans h.symm)
        simp only [extCol, huw, hvw, ↓reduceDIte]
        exact fun heq ↦ ha_not ⟨v.1, Finset.mem_erase.mpr ⟨hvw, v.2⟩⟩
          (G.adj_symm (huw ▸ huv)) heq.symm
      · by_cases hvw : v.1 = w
        · simp only [extCol, huw, hvw, ↓reduceDIte]
          exact fun heq ↦ ha_not ⟨u.1, Finset.mem_erase.mpr ⟨huw, u.2⟩⟩ (hvw ▸ huv) heq
        · simp only [extCol, huw, hvw, ↓reduceDIte]
          exact (Finset.mem_filter.mp hc').2 ⟨u.1, Finset.mem_erase.mpr ⟨huw, u.2⟩⟩
            ⟨v.1, Finset.mem_erase.mpr ⟨hvw, v.2⟩⟩ huv
    have hP_card : (q - d) * P'.card ≤ P.card :=
      (by simp [mul_comm] : (q - d) * P'.card = ∑ _c' ∈ P', (q - d)).trans_le
        ((Finset.sum_le_sum hfib).trans_eq (Finset.card_eq_sum_card_fiberwise hmap).symm)
    exact (Nat.mul_le_mul_left (q - d) hcol).trans hP_card

private lemma rpow_neg_le_one_sub {b α r x : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hbr : b ^ (-(α * r)) ≤ 1 - r) (hx0 : 0 ≤ x) (hxr : x ≤ r) :
    b ^ (-(α * x)) ≤ 1 - x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(α * r * Real.log b)))
    (show (0 : ℝ) ≤ 1 - x / r by rw [sub_nonneg, div_le_one hr]; exact hxr)
    (show (0 : ℝ) ≤ x / r by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hlhs : x / r * -(α * r * Real.log b) = Real.log b * -(α * x) := by field_simp [hr.ne']
  have hexp_r : Real.exp (-(α * r * Real.log b)) = b ^ (-(α * r)) := by
    rw [Real.rpow_def_of_pos hb]; congr 1; ring
  rw [hlhs, hexp_r, ← Real.rpow_def_of_pos hb] at hconv
  have h1 : x / r * b ^ (-(α * r)) ≤ x / r * (1 - r) :=
    mul_le_mul_of_nonneg_left hbr (by positivity)
  have h2 : (1 - x / r) + x / r * (1 - r) = 1 - x := by field_simp [hr.ne']; ring
  linarith

private lemma properColoring_prob_ge_of_rpow_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m q : ℕ} {b α r : ℝ}
    (hm : G.edgeFinset.card ≤ m) (hq_pos : 1 ≤ q) (hb : 1 ≤ b) (hα : 0 ≤ α) (hr : 0 < r)
    (hr1 : r ≤ 1) (hbr : b ^ (-(α * r)) ≤ 1 - r)
    (hratio : Real.sqrt (2 * (m : ℝ)) / (q : ℝ) ≤ r) :
    b ^ (-(α * ((m : ℝ) / (q : ℝ)))) ≤
      ((properColoringFinset G q).card : ℝ) / ((q : ℝ) ^ Fintype.card V) := by
  obtain ⟨ds, hlen, hsum, hbound, hcol⟩ :=
    exists_backDeg_list_properColoring_ge G q (Fintype.card V) Finset.univ Finset.card_univ
  have htwice_univ : twiceEdgesIn G (Finset.univ : Finset V) = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]; unfold twiceEdgesIn
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
  have hsum_eq : ds.sum = G.edgeFinset.card := by omega
  have hq_gt : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_le_r : ∀ d ∈ ds, (d : ℝ) / (q : ℝ) ≤ r := fun d hd ↦ by
    have hdsq : (d : ℝ) ^ 2 ≤ 2 * (m : ℝ) := by
      have : d * d ≤ 2 * m := by have := htwice_univ ▸ hbound d hd; nlinarith
      exact_mod_cast (show d ^ 2 ≤ 2 * m by simpa [sq] using this)
    exact (div_le_div_of_nonneg_right
      (by rw [← Real.sqrt_sq (Nat.cast_nonneg d)]; exact Real.sqrt_le_sqrt hdsq) hq_gt.le).trans
      hratio
  have hprod_ge : ∀ L : List ℕ, (∀ d ∈ L, (d : ℝ) / (q : ℝ) ≤ r) →
      b ^ (-(α * ((L.sum : ℝ) / (q : ℝ)))) ≤
        ((L.map fun d ↦ q - d).prod : ℝ) / ((q : ℝ) ^ L.length) := by
    intro L; induction L with
    | nil => intro _; simp
    | cons d rest ih =>
      intro hL
      have hd_r := hL d (List.mem_cons_self ..)
      have hd_q : d ≤ q := by
        have h1 : (d : ℝ) / (q : ℝ) ≤ 1 := hd_r.trans hr1
        rw [div_le_one hq_gt] at h1; exact_mod_cast h1
      have hstep : b ^ (-(α * ((d : ℝ) / (q : ℝ)))) ≤ ((q - d : ℕ) : ℝ) / (q : ℝ) := by
        rw [Nat.cast_sub hd_q, sub_div, div_self hq_gt.ne']
        exact rpow_neg_le_one_sub (by linarith) hr hbr (by positivity) hd_r
      simp only [List.sum_cons, Nat.cast_add, List.map_cons, List.prod_cons, List.length_cons,
        Nat.cast_mul, pow_succ']
      rw [mul_div_mul_comm,
        show -(α * (((d : ℝ) + (rest.sum : ℝ)) / (q : ℝ))) =
          -(α * ((d : ℝ) / (q : ℝ))) + -(α * ((rest.sum : ℝ) / (q : ℝ))) by ring,
        Real.rpow_add (by linarith)]
      exact mul_le_mul hstep (ih fun x hx ↦ hL x (List.mem_cons_of_mem d hx))
        (Real.rpow_nonneg (by linarith) _) (by positivity)
  let Uuniv : Finset V := Finset.univ
  have hcard_eq : ((Finset.univ : Finset (Uuniv → Fin q)).filter
      fun c ↦ ∀ u v : Uuniv, G.Adj u.1 v.1 → c u ≠ c v).card = (properColoringFinset G q).card :=
    Finset.card_bij (fun c _ v ↦ c ⟨v, Finset.mem_univ v⟩)
      (fun c hc ↦ mem_properColoringFinset_iff.mpr fun u v huv ↦
        (Finset.mem_filter.mp hc).2 ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ huv)
      (fun _ _ _ _ h ↦ funext fun u ↦ congrFun h u.1)
      (fun c hc ↦ ⟨fun u ↦ c u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv ↦
        (mem_properColoringFinset_iff.mp hc) u.1 v.1 huv⟩, rfl⟩)
  have hmon : b ^ (-(α * ((m : ℝ) / (q : ℝ)))) ≤ b ^ (-(α * ((ds.sum : ℝ) / (q : ℝ)))) :=
    Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by exact_mod_cast (hsum_eq ▸ hm)) hq_gt.le) hα))
  have hdiv : ((ds.map fun d ↦ q - d).prod : ℝ) / ((q : ℝ) ^ ds.length) ≤
      ((properColoringFinset G q).card : ℝ) / ((q : ℝ) ^ Fintype.card V) := by
    rw [hlen, ← hcard_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcol) (pow_nonneg hq_gt.le _)
  exact hmon.trans ((hprod_ge ds hd_le_r).trans hdiv)

/-- Generalized chromatic coding bound: for any finite graph `G` with
at most `m` edges and `q ≥ max 1 ⌈√(8m)⌉`, the uniform fraction of proper `q`-colorings of `G` is
at least `(2e)^(-√(m/8))`. -/
theorem propo_chromatic_of_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m q : ℕ} (hm : G.edgeFinset.card ≤ m) (hq_pos : 1 ≤ q)
    (hq : Real.sqrt (8 * (m : ℝ)) ≤ (q : ℝ)) :
    (2 * Real.exp 1) ^ (-Real.sqrt ((m : ℝ) / 8)) ≤
      ((properColoringFinset G q).card : ℝ) / ((q : ℝ) ^ Fintype.card V) := by
  have hq_gt : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt8 : Real.sqrt (8 * (m : ℝ)) = 2 * Real.sqrt (2 * (m : ℝ)) := by
    rw [show (8 : ℝ) * (m : ℝ) = (2 : ℝ) ^ 2 * (2 * (m : ℝ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have h4half : (4 : ℝ) ^ (-(1 * (1 / 2 : ℝ))) ≤ 1 - 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hmain := properColoring_prob_ge_of_rpow_bound G hm hq_pos (b := 4) (α := 1) (r := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h4half
    (by rw [div_le_div_iff₀ hq_gt (by norm_num : (0 : ℝ) < 2)]; linarith)
  have hdiv_le : (m : ℝ) / (q : ℝ) ≤ Real.sqrt ((m : ℝ) / 8) := by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      calc (m : ℝ) / (q : ℝ) ≤ (m : ℝ) / Real.sqrt (8 * (m : ℝ)) :=
            div_le_div_of_nonneg_left hm_pos.le (Real.sqrt_pos.mpr (by positivity)) hq
        _ = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) / (Real.sqrt 8 * Real.sqrt (m : ℝ)) := by
            rw [Real.mul_self_sqrt hm_pos.le, Real.sqrt_mul (by norm_num) (m : ℝ)]
        _ = Real.sqrt (m : ℝ) / Real.sqrt 8 :=
            mul_div_mul_right _ _ (Real.sqrt_pos.mpr hm_pos).ne'
        _ = Real.sqrt ((m : ℝ) / 8) := (Real.sqrt_div hm_pos.le 8).symm
  have h4_le_2e : (4 : ℝ) ≤ 2 * Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  calc (2 * Real.exp 1) ^ (-Real.sqrt ((m : ℝ) / 8))
      ≤ (4 : ℝ) ^ (-Real.sqrt ((m : ℝ) / 8)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_le_rpow (by norm_num) h4_le_2e (Real.sqrt_nonneg _))
    _ ≤ (4 : ℝ) ^ (-(1 * ((m : ℝ) / (q : ℝ)))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (by linarith)
    _ ≤ ((properColoringFinset G q).card : ℝ) / ((q : ℝ) ^ Fintype.card V) := hmain

/-- **Chromatic coding probability lemma** (`\label{propo:chromatic}`, `main.tex:1598-1600`,
Alon–Lokshtanov–Saurabh 2009 Lemma 2): coloring any finite graph `G` on `m ≥ 1` edges uniformly at
random with `q = ⌈√(8m)⌉` colors produces a proper coloring with probability at least
`(2e)^(-√(m/8))`. -/
theorem propo_chromatic {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 1 ≤ G.edgeFinset.card) :
    let q := Nat.ceil (Real.sqrt (8 * (G.edgeFinset.card : ℝ)))
    (2 * Real.exp 1) ^ (-Real.sqrt ((G.edgeFinset.card : ℝ) / 8)) ≤
      ((properColoringFinset G q).card : ℝ) / ((q : ℝ) ^ Fintype.card V) :=
  propo_chromatic_of_le G le_rfl (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    (Nat.le_ceil _)

/-- Companion proper-coloring lower bound with `q = ⌈2√k⌉` colors: any finite graph `G` with at
most `k ≥ 1` edges is properly `q`-colored with probability at least `2^(-2√k)`. -/
theorem properColoring_prob_ge_two_neg_two_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hm : G.edgeFinset.card ≤ k) :
    let q := Nat.ceil (2 * Real.sqrt (k : ℝ))
    (2 : ℝ) ^ (-(2 * Real.sqrt (k : ℝ))) ≤
      ((properColoringFinset G q).card : ℝ) / ((q : ℝ) ^ Fintype.card V) := by
  dsimp only
  set q := Nat.ceil (2 * Real.sqrt (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge : 2 * Real.sqrt (k : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
  have hq_pos : 1 ≤ q := Nat.ceil_pos.mpr (by positivity)
  have hq_gt : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : Real.sqrt (2 * (k : ℝ)) / (q : ℝ) ≤ 3 / 4 := by
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_le_div_iff₀ hq_gt (by norm_num : (0 : ℝ) < 4)]
    have := mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg (k : ℝ))
    linarith
  have hmain := properColoring_prob_ge_of_rpow_bound G hm hq_pos (b := 2) (α := 4) (r := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hratio
  have hexp : 4 * ((k : ℝ) / (q : ℝ)) ≤ 2 * Real.sqrt (k : ℝ) := by
    calc 4 * ((k : ℝ) / (q : ℝ)) = (4 * (k : ℝ)) / (q : ℝ) := by ring
      _ ≤ (4 * (k : ℝ)) / (2 * Real.sqrt (k : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hq_ge
      _ = (2 * Real.sqrt (k : ℝ)) * (2 * Real.sqrt (k : ℝ)) / (2 * Real.sqrt (k : ℝ)) := by
          congr 1; linarith [Real.mul_self_sqrt hk_pos.le]
      _ = 2 * Real.sqrt (k : ℝ) := mul_div_cancel_right₀ _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hexp)).trans hmain

end ChromaticCoding

/-! ### 2. Colorful `Subset-FAST` and `obs:goodcoloring` -/

section ColorfulSubsetFAST
variable {V α : Type*}

/-- An arc set `F` is colorful with respect to `c : V → α` (`main.tex:1613`) if no arc of `F` is
monochromatic. -/
def IsColorfulArcSet (c : V → α) (F : Set (V × V)) : Prop :=
  ∀ ⦃e : V × V⦄, e ∈ F → c e.1 ≠ c e.2

@[simp, grind =] theorem isColorfulArcSet_iff {c : V → α} {F : Set (V × V)} :
    IsColorfulArcSet c F ↔ ∀ ⦃e : V × V⦄, e ∈ F → c e.1 ≠ c e.2 := .rfl

theorem IsColorfulArcSet.subset {c : V → α} {F₁ F₂ : Set (V × V)} (h : IsColorfulArcSet c F₂)
    (hsub : F₁ ⊆ F₂) : IsColorfulArcSet c F₁ :=
  fun _ he ↦ h (hsub he)

theorem isColorfulArcSet_empty (c : V → α) : IsColorfulArcSet c ∅ :=
  fun _ he ↦ he.elim

theorem isColorfulArcSet_revArcSet {c : V → α} {F : Set (V × V)} :
    IsColorfulArcSet c (revArcSet F) ↔ IsColorfulArcSet c F :=
  ⟨fun h _ he ↦ (h (e := (_, _)) he).symm, fun h _ he ↦ (h he).symm⟩

/-- A colorful deletion `$S$-feedback arc set` of `(D, S, c)`. -/
def IsColoredSFeedbackArcSet (D : Digraph V) (S : Set V) (c : V → α) (F : Set (V × V)) : Prop :=
  IsSFeedbackArcSet D S F ∧ IsColorfulArcSet c F

@[simp, grind =] theorem isColoredSFeedbackArcSet_iff {D : Digraph V} {S : Set V} {c : V → α}
    {F : Set (V × V)} :
    IsColoredSFeedbackArcSet D S c F ↔ IsSFeedbackArcSet D S F ∧ IsColorfulArcSet c F := .rfl

/-- A colorful reversal `$S$-feedback arc set` of `(D, S, c)` (`main.tex:1615`). -/
def IsColoredSFeedbackArcSetRev (D : Digraph V) (S : Set V) (c : V → α) (F : Set (V × V)) : Prop :=
  IsSFeedbackArcSetRev D S F ∧ IsColorfulArcSet c F

@[simp, grind =] theorem isColoredSFeedbackArcSetRev_iff {D : Digraph V} {S : Set V} {c : V → α}
    {F : Set (V × V)} :
    IsColoredSFeedbackArcSetRev D S c F ↔ IsSFeedbackArcSetRev D S F ∧ IsColorfulArcSet c F := .rfl

theorem IsColoredSFeedbackArcSetRev.to_del {D : Digraph V} {S : Set V} {c : V → α}
    {F : Set (V × V)} (hF : IsColoredSFeedbackArcSetRev D S c F) :
    IsColoredSFeedbackArcSet D S c F :=
  ⟨hF.1.to_isSFeedbackArcSet, hF.2⟩

/-- Decision predicate for `Colorful Subset-FAST` (`main.tex:1615`): whether there exists a finite
colorful reversal `$S$-feedback arc set` of size at most `k : ℤ`. -/
def IsColoredSubsetFASTYes (T : Digraph V) (S : Set V) (c : V → α) (k : ℤ) : Prop :=
  ∃ F : Set (V × V), F.Finite ∧ (F.ncard : ℤ) ≤ k ∧ IsColoredSFeedbackArcSetRev T S c F

@[simp, grind =] theorem isColoredSubsetFASTYes_iff {T : Digraph V} {S : Set V} {c : V → α}
    {k : ℤ} :
    IsColoredSubsetFASTYes T S c k ↔
      ∃ F : Set (V × V), F.Finite ∧ (F.ncard : ℤ) ≤ k ∧ IsColoredSFeedbackArcSetRev T S c F := .rfl

/-- Deletion and reversal formulations of `Colorful Subset-FAST` coincide on any loopless digraph
`D`. -/
theorem isColoredSubsetFASTYes_iff_exists_del {D : Digraph V} (hD : D.IsLoopless)
    {S : Set V} {c : V → α} {k : ℤ} :
    IsColoredSubsetFASTYes D S c k ↔
      ∃ F : Set (V × V), F.Finite ∧ (F.ncard : ℤ) ≤ k ∧ IsColoredSFeedbackArcSet D S c F := by
  refine ⟨fun ⟨F, hFfin, hcard, hF⟩ ↦ ⟨F, hFfin, hcard, hF.to_del⟩,
    fun ⟨F, hFfin, hcard, hFdel, hFcol⟩ ↦ ?_⟩
  obtain ⟨F', hF'sub, hF'min⟩ := exists_minimal_subset_of_finite hFfin hFdel
  have hle : F'.ncard ≤ F.ncard := Set.ncard_le_ncard hF'sub hFfin
  exact ⟨F', hFfin.subset hF'sub, by omega,
    isSFeedbackArcSetRev_of_minimal_isSFeedbackArcSet hD hF'min, hFcol.subset hF'sub⟩

/-- Minimum cardinality of a finite colorful reversal `$S$-feedback arc set` of `(D, S, c)`. -/
noncomputable def colorfulSfas (D : Digraph V) (S : Set V) (c : V → α) : ℕ :=
  sInf {m : ℕ | ∃ F : Set (V × V), F.Finite ∧ F.ncard = m ∧ IsColoredSFeedbackArcSetRev D S c F}

/-- On a loopless digraph, `colorfulSfas` equals the minimum size of a finite colorful deletion
`$S$-feedback arc set`. -/
theorem colorfulSfas_eq_sInf_del {D : Digraph V} (hD : D.IsLoopless)
    (S : Set V) (c : V → α) :
    colorfulSfas D S c =
      sInf {m : ℕ | ∃ F : Set (V × V), F.Finite ∧ F.ncard = m ∧
        IsColoredSFeedbackArcSet D S c F} := by
  let Sr := {m : ℕ | ∃ F, F.Finite ∧ F.ncard = m ∧ IsColoredSFeedbackArcSetRev D S c F}
  let Sd := {m : ℕ | ∃ F, F.Finite ∧ F.ncard = m ∧ IsColoredSFeedbackArcSet D S c F}
  change sInf Sr = sInf Sd
  have hne_iff : Sr.Nonempty ↔ Sd.Nonempty := by
    refine ⟨fun ⟨_, F, hfin, _, hF⟩ ↦ ⟨F.ncard, F, hfin, rfl, hF.to_del⟩,
      fun ⟨_, F, hfin, _, hdel, hcol⟩ ↦ ?_⟩
    obtain ⟨F', hsub, hmin⟩ := exists_minimal_subset_of_finite hfin hdel
    exact ⟨F'.ncard, F', hfin.subset hsub, rfl,
      isSFeedbackArcSetRev_of_minimal_isSFeedbackArcSet hD hmin, hcol.subset hsub⟩
  by_cases hne : Sr.Nonempty
  · apply le_antisymm
    · obtain ⟨F, hfin, hcard, hdel, hcol⟩ := Nat.sInf_mem (hne_iff.mp hne)
      obtain ⟨F', hsub, hmin⟩ := exists_minimal_subset_of_finite hfin hdel
      exact (Nat.sInf_le (s := Sr) ⟨F', hfin.subset hsub, rfl,
        isSFeedbackArcSetRev_of_minimal_isSFeedbackArcSet hD hmin, hcol.subset hsub⟩).trans
        (hcard ▸ Set.ncard_le_ncard hsub hfin)
    · obtain ⟨F, hfin, hcard, hrev⟩ := Nat.sInf_mem hne
      exact hcard ▸ Nat.sInf_le (s := Sd) ⟨F, hfin, rfl, hrev.to_del⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne,
      Set.not_nonempty_iff_eq_empty.mp fun h ↦ hne (hne_iff.mpr h)]

/-- **Good-coloring probability bound** (`\label{obs:goodcoloring}`, `main.tex:1605-1611`):
for any loopless digraph `T` on a finite vertex set `V` and any arc subset `O ⊆ T.arcSet` of size
at most `k ≥ 1`, a uniform random `⌈√(8k)⌉`-coloring of `V` makes `O` colorful with probability
at least `(2e)^(-√(k/8))`. -/
theorem obs_goodcoloring [Fintype V] [DecidableEq V] {T : Digraph V} (hT : T.IsLoopless)
    {O : Set (V × V)} [DecidablePred (· ∈ O)] (hO : O ⊆ T.arcSet) {k : ℕ} (hk : 1 ≤ k)
    (hcard : O.ncard ≤ k) :
    let q := Nat.ceil (Real.sqrt (8 * (k : ℝ)))
    (2 * Real.exp 1) ^ (-Real.sqrt ((k : ℝ) / 8)) ≤
      ((Finset.univ.filter fun c : V → Fin q ↦ ∀ e : V × V, e ∈ O → c e.1 ≠ c e.2).card : ℝ) /
        ((q : ℝ) ^ Fintype.card V) := by
  classical
  dsimp only
  set q := Nat.ceil (Real.sqrt (8 * (k : ℝ)))
  let G : SimpleGraph V := (Digraph.ofArcSet O).toSimpleGraphInclusive
  have hG_adj : ∀ u v : V, G.Adj u v ↔ (u, v) ∈ O ∨ (v, u) ∈ O := fun u v ↦ by
    simp only [G, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.ofArcSet_adj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun huv ↦ hT.ne_of_adj (hO huv))
      (fun hvu ↦ (hT.ne_of_adj (hO hvu)).symm), h⟩⟩
  have hG_card : G.edgeFinset.card ≤ k := by
    have hsub : G.edgeFinset ⊆ O.toFinset.image (fun e : V × V ↦ s(e.1, e.2)) := by
      intro e he; induction e using Sym2.ind with
      | _ u v =>
        rcases (hG_adj u v).mp (SimpleGraph.mem_edgeFinset.mp he) with huv | hvu
        · exact Finset.mem_image.mpr ⟨(u, v), Set.mem_toFinset.mpr huv, rfl⟩
        · exact Finset.mem_image.mpr ⟨(v, u), Set.mem_toFinset.mpr hvu, Sym2.eq_swap⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (by rwa [← Set.ncard_coe_finset, Set.coe_toFinset]))
  have hfilt : (Finset.univ.filter fun c : V → Fin q ↦ ∀ e : V × V, e ∈ O → c e.1 ≠ c e.2) =
      properColoringFinset G q := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_properColoringFinset_iff,
      hG_adj]
    exact ⟨fun h u v huv ↦ huv.elim (h (u, v)) fun hvu ↦ (h (v, u) hvu).symm,
      fun h ⟨u, v⟩ huv ↦ h u v (.inl huv)⟩
  rw [hfilt]
  exact propo_chromatic_of_le G hG_card (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    (Nat.le_ceil _)

end ColorfulSubsetFAST

/-! ### 3. Color-Class Feasibility and Ordering Observations (`obs:color1`, `obs:color2`) -/

section ColorObservations
variable {V α : Type*}

/-- Color class `V_i = {v : V | c v = i}` of vertices assigned color `i`. -/
def colorClass (c : V → α) (i : α) : Set V := {v : V | c v = i}

@[simp, grind =] theorem mem_colorClass_iff {c : V → α} {i : α} {v : V} :
    v ∈ colorClass c i ↔ c v = i := .rfl

/-- A coloring `c : V → α` is color-feasible for `(D, S)` if every induced monochromatic
subdigraph `D[V_i]` is `$S$-acyclic`. -/
def IsColorFeasible (D : Digraph V) (S : Set V) (c : V → α) : Prop :=
  ∀ i : α, IsSAcyclic (D.induce (colorClass c i)) {v | (v : V) ∈ S}

@[grind =] theorem isColorFeasible_iff {D : Digraph V} {S : Set V} {c : V → α} :
    IsColorFeasible D S c ↔ ∀ i : α, IsSAcyclic (D.induce (colorClass c i)) {v | (v : V) ∈ S} :=
  .rfl

/-- **Necessary feasibility of color classes** (`\label{obs:color1}`, `main.tex:1624-1626`):
if `(D, S, c)` admits a colorful deletion `$S$-feedback arc set`, then every monochromatic
subdigraph `D[V_i]` is `$S$-acyclic`. -/
theorem obs_color1 {D : Digraph V} {S : Set V} {c : V → α} {F : Set (V × V)}
    (hF : IsColoredSFeedbackArcSet D S c F) : IsColorFeasible D S c := by
  intro i; rw [isSAcyclic_iff_forall_not_transGen]; intro s hs htr
  have hlift : ∀ {x y : colorClass c i}, TransGen (D.induce (colorClass c i)).Adj x y →
      TransGen (deleteArcs D F).Adj x.1 y.1 := by
    intro x y hxy
    induction hxy with
    | @single b hstep =>
      exact .single ⟨Digraph.induce_adj.mp hstep, fun hmem ↦ hF.2 hmem (x.2.trans b.2.symm)⟩
    | @tail b d _ hstep ih =>
      exact ih.tail ⟨Digraph.induce_adj.mp hstep, fun hmem ↦ hF.2 hmem (b.2.trans d.2.symm)⟩
  exact (isSAcyclic_iff_forall_not_transGen.mp hF.1.2) s.1 hs (hlift htr)

/-- Color-feasibility is both necessary and sufficient for the existence of a colorful deletion
`$S$-feedback arc set`. -/
theorem isColorFeasible_iff_exists_isColoredSFeedbackArcSet {D : Digraph V} {S : Set V}
    {c : V → α} :
    IsColorFeasible D S c ↔ ∃ F : Set (V × V), IsColoredSFeedbackArcSet D S c F := by
  refine ⟨fun hfeas ↦ ?_, fun ⟨_, hF⟩ ↦ obs_color1 hF⟩
  let F : Set (V × V) := {e ∈ D.arcSet | c e.1 ≠ c e.2}
  refine ⟨F, ⟨fun _ he ↦ he.1, ?_⟩, fun _ he ↦ he.2⟩
  rw [isSAcyclic_iff_forall_not_transGen]; intro s hs htr
  have hlift : ∀ {u v : V}, TransGen (deleteArcs D F).Adj u v →
      c v = c u ∧ ∀ (hu : u ∈ colorClass c (c u)) (hv : v ∈ colorClass c (c u)),
        TransGen (D.induce (colorClass c (c u))).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v huv
    induction huv with
    | @single b hstep =>
      have heq : c b = c u := by by_contra hne; exact hstep.2 ⟨hstep.1, Ne.symm hne⟩
      exact ⟨heq, fun hu hb ↦ .single (Digraph.induce_adj.mpr hstep.1)⟩
    | @tail b d _ hbd ih =>
      have hbd_eq : c d = c b := by by_contra hne; exact hbd.2 ⟨hbd.1, Ne.symm hne⟩
      exact ⟨hbd_eq.trans ih.1, fun hu hd ↦ (ih.2 hu ih.1).tail (Digraph.induce_adj.mpr hbd.1)⟩
  exact (isSAcyclic_iff_forall_not_transGen.mp (hfeas (c s))) ⟨s, rfl⟩ hs ((hlift htr).2 rfl rfl)

/-- Existence of a minimum-size colorful reversal `$S$-feedback arc set` on any finite, loopless,
color-feasible instance. -/
theorem exists_isColoredSFeedbackArcSetRev_ncard_eq [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {S : Set V} {c : V → α} (hfeas : IsColorFeasible D S c) :
    ∃ F : Set (V × V), F.ncard = colorfulSfas D S c ∧ IsColoredSFeedbackArcSetRev D S c F := by
  obtain ⟨F₀, hF₀del, hF₀col⟩ := isColorFeasible_iff_exists_isColoredSFeedbackArcSet.mp hfeas
  obtain ⟨F₁, hsub, hmin⟩ := exists_minimal_subset_of_finite (Set.toFinite F₀) hF₀del
  have hne : {m : ℕ | ∃ F : Set (V × V), F.Finite ∧ F.ncard = m ∧
      IsColoredSFeedbackArcSetRev D S c F}.Nonempty :=
    ⟨F₁.ncard, F₁, Set.toFinite F₁, rfl,
      isSFeedbackArcSetRev_of_minimal_isSFeedbackArcSet hD hmin, hF₀col.subset hsub⟩
  obtain ⟨F, -, hcard, hF⟩ := Nat.sInf_mem hne
  exact ⟨F, hcard, hF⟩

theorem colorfulSfas_le_of_isColoredSFeedbackArcSet [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {S : Set V} {c : V → α} {F : Set (V × V)} (hF : IsColoredSFeedbackArcSet D S c F) :
    colorfulSfas D S c ≤ F.ncard := by
  rw [colorfulSfas_eq_sInf_del hD S c]; exact Nat.sInf_le ⟨F, Set.toFinite F, rfl, hF⟩

theorem colorfulSfas_le_of_isColoredSFeedbackArcSetRev [Finite V] {D : Digraph V}
    {S : Set V} {c : V → α} {F : Set (V × V)} (hF : IsColoredSFeedbackArcSetRev D S c F) :
    colorfulSfas D S c ≤ F.ncard :=
  Nat.sInf_le ⟨F, Set.toFinite F, rfl, hF⟩

/-- Characterization of `IsColoredSubsetFASTYes` via `IsColorFeasible` and `colorfulSfas`. -/
theorem isColoredSubsetFASTYes_iff_colorfulSfas_le [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {S : Set V} {c : V → α} {k : ℤ} :
    IsColoredSubsetFASTYes D S c k ↔ IsColorFeasible D S c ∧ (colorfulSfas D S c : ℤ) ≤ k := by
  refine ⟨fun ⟨F, _, hcard, hF⟩ ↦ ⟨obs_color1 hF.to_del,
    Int.le_trans (Int.ofNat_le.mpr (colorfulSfas_le_of_isColoredSFeedbackArcSetRev hF)) hcard⟩,
    fun ⟨hfeas, hle⟩ ↦ ?_⟩
  obtain ⟨F, hcard, hF⟩ := exists_isColoredSFeedbackArcSetRev_ncard_eq hD hfeas
  exact ⟨F, Set.toFinite F, by omega, hF⟩

/-- Reversing a colorful arc set leaves every monochromatic induced subdigraph unchanged. -/
theorem reverseArcs_induce_colorClass_eq {T : Digraph V} {c : V → α} {F : Set (V × V)}
    (hF : IsColorfulArcSet c F) (i : α) :
    (reverseArcs T F).induce (colorClass c i) = T.induce (colorClass c i) := by
  ext u v; simp only [Digraph.induce_adj, reverseArcs_adj]
  have h1 : (u.1, v.1) ∉ F := fun h ↦ hF h (u.2.trans v.2.symm)
  have h2 : (v.1, u.1) ∉ F := fun h ↦ hF h (v.2.trans u.2.symm)
  simp [h1, h2]

private lemma reverseArcs_adj_of_induce_colorClass {T : Digraph V} {c : V → α} {F : Set (V × V)}
    (hF : IsColorfulArcSet c F) {i : α} {u v : colorClass c i}
    (huv : (T.induce (colorClass c i)).Adj u v) : (reverseArcs T F).Adj u.1 v.1 := by
  have h1 : ((reverseArcs T F).induce (colorClass c i)).Adj u v := by
    rw [reverseArcs_induce_colorClass_eq hF i]; exact huv
  exact Digraph.induce_adj.mp h1

/-- Vertices in the same part of a color-class `$S$-topological ordering` map to the same part of
the global `$S$-topological ordering` of `T ⊛ F`. -/
theorem obs_color2_eq_idx_of_same_part {T : Digraph V} (hT : T.IsTournament) {S : Set V}
    {c : V → α} {F : Set (V × V)} (hF : IsColoredSFeedbackArcSetRev T S c F) {i : α}
    (ord_i : STopologicalOrdering (T.induce (colorClass c i)) {v | (v : V) ∈ S})
    (ord : STopologicalOrdering (reverseArcs T F) S) {u v : colorClass c i}
    (heq : ord_i.idx u = ord_i.idx v) :
    ord.idx u.1 = ord.idx v.1 := by
  have hTF_or := (isTournament_reverseArcs hT hF.1.1).isOriented
  obtain ⟨C, hC⟩ := ord_i.is_scc (ord_i.idx u)
  have huC : u ∈ C.carrier := hC ▸ ord_i.mem_part_idx u
  have hvC : v ∈ C.carrier := hC ▸ heq ▸ ord_i.mem_part_idx v
  have hlift : ∀ {x y : colorClass c i},
      ReflTransGen (T.induce (colorClass c i)).Adj x y → ord.idx x.1 ≤ ord.idx y.1 := by
    intro x y hxy
    induction hxy with
    | refl => exact le_rfl
    | @tail b d _ hbd ih =>
      exact ih.trans (ord.idx_le_of_adj hTF_or (reverseArcs_adj_of_induce_colorClass hF.2 hbd))
  exact le_antisymm (hlift (Digraph.SCC.reflTransGen_of_mem_carrier huC hvC))
    (hlift (Digraph.SCC.reflTransGen_of_mem_carrier hvC huC))

/-- Strict part order in a color-class `$S$-topological ordering` is weakly preserved in `T ⊛ F`. -/
theorem obs_color2_idx_le_of_lt {T : Digraph V} (hT : T.IsTournament) {S : Set V} {c : V → α}
    {F : Set (V × V)} (hF : IsColoredSFeedbackArcSetRev T S c F) {i : α}
    (ord_i : STopologicalOrdering (T.induce (colorClass c i)) {v | (v : V) ∈ S})
    (ord : STopologicalOrdering (reverseArcs T F) S) {u v : colorClass c i}
    (hlt : ord_i.idx u < ord_i.idx v) :
    ord.idx u.1 ≤ ord.idx v.1 :=
  ord.idx_le_of_adj (isTournament_reverseArcs hT hF.1.1).isOriented
    (reverseArcs_adj_of_induce_colorClass hF.2
      (ord_i.adj_of_lt hlt (ord_i.mem_part_idx u) (ord_i.mem_part_idx v)))

/-- **Color-class terminal order preservation** (`\label{obs:color2}` (i), `main.tex:1640`):
for any terminals `s₁, s₂ ∈ V_i ∩ S` with `s₁ <_{σ_i} s₂`, we have `s₁ <_{σ} s₂` in the unique
`$S$-topological ordering` `σ` of `T ⊛ F`. -/
theorem obs_color2_terminals_lt {T : Digraph V} (hT : T.IsTournament) {S : Set V} {c : V → α}
    {F : Set (V × V)} (hF : IsColoredSFeedbackArcSetRev T S c F) {i : α}
    (ord_i : STopologicalOrdering (T.induce (colorClass c i)) {v | (v : V) ∈ S})
    (ord : STopologicalOrdering (reverseArcs T F) S) {s₁ s₂ : colorClass c i}
    (hs₁ : s₁.1 ∈ S) (hlt : ord_i.idx s₁ < ord_i.idx s₂) :
    ord.idx s₁.1 < ord.idx s₂.1 :=
  ord.idx_lt_of_adj_of_mem_left (isTournament_reverseArcs hT hF.1.1).isOriented hs₁
    (reverseArcs_adj_of_induce_colorClass hF.2
      (ord_i.adj_of_lt hlt (ord_i.mem_part_idx s₁) (ord_i.mem_part_idx s₂)))

/-- **Betweenness preservation for non-terminals** (`\label{obs:color2}` (ii), `main.tex:1641`):
any vertex `v ∈ V_i` strictly between terminals `s₁, s₂ ∈ V_i ∩ S` in `σ_i` remains strictly
between `s₁` and `s₂` in the global `$S$-topological ordering` `σ` of `T ⊛ F`. -/
theorem obs_color2_between_terminals {T : Digraph V} (hT : T.IsTournament) {S : Set V} {c : V → α}
    {F : Set (V × V)} (hF : IsColoredSFeedbackArcSetRev T S c F) {i : α}
    (ord_i : STopologicalOrdering (T.induce (colorClass c i)) {v | (v : V) ∈ S})
    (ord : STopologicalOrdering (reverseArcs T F) S) {s₁ s₂ v : colorClass c i}
    (hs₁ : s₁.1 ∈ S) (hs₂ : s₂.1 ∈ S)
    (h1 : ord_i.idx s₁ < ord_i.idx v) (h2 : ord_i.idx v < ord_i.idx s₂) :
    ord.idx s₁.1 < ord.idx v.1 ∧ ord.idx v.1 < ord.idx s₂.1 :=
  ⟨ord.idx_lt_of_adj_of_mem_left (isTournament_reverseArcs hT hF.1.1).isOriented hs₁
      (reverseArcs_adj_of_induce_colorClass hF.2
        (ord_i.adj_of_lt h1 (ord_i.mem_part_idx s₁) (ord_i.mem_part_idx v))),
    ord.idx_lt_of_adj_of_mem_right (isTournament_reverseArcs hT hF.1.1).isOriented hs₂
      (reverseArcs_adj_of_induce_colorClass hF.2
        (ord_i.adj_of_lt h2 (ord_i.mem_part_idx v) (ord_i.mem_part_idx s₂)))⟩

end ColorObservations

/-! ### 4. Monochromatic-SCC Contraction, `Fin 3` Counterexample, and Repaired `lem:equi` -/

section MonochromaticSCCContraction
variable {V α : Type*}

/-- Vertices of the monochromatic-SCC contracted instance `T'` (`main.tex:1651-1653`): pairs
`⟨i, C⟩` where `i : α` is a color and `C` is a maximal SCC of `T[V_i]`. -/
abbrev MonoSCC (T : Digraph V) (c : V → α) :=
  Σ i : α, (T.induce (colorClass c i)).SCC

/-- Quotient map sending a vertex `v : V` to its monochromatic SCC in `MonoSCC T c`. -/
def toMonoSCC (T : Digraph V) (c : V → α) (v : V) : MonoSCC T c :=
  ⟨c v, (T.induce (colorClass c (c v))).toSCC ⟨v, rfl⟩⟩

/-- Vertex set in `V` represented by a monochromatic SCC `C : MonoSCC T c`. -/
def MonoSCC.carrier {T : Digraph V} {c : V → α} (C : MonoSCC T c) : Set V :=
  Subtype.val '' C.2.carrier

theorem MonoSCC.mem_carrier_iff {T : Digraph V} {c : V → α} {C : MonoSCC T c} {v : V} :
    v ∈ C.carrier ↔ toMonoSCC T c v = C := by
  rcases C with ⟨i, C₀⟩
  simp only [MonoSCC.carrier, Set.mem_image, Digraph.SCC.mem_carrier, toMonoSCC]
  refine ⟨fun ⟨⟨u, hu⟩, hC, hval⟩ ↦ ?_, fun heq ↦ ?_⟩
  · subst hval; subst hu; exact Sigma.ext rfl (heq_of_eq hC)
  · have hi : c v = i := congrArg Sigma.fst heq; subst hi
    exact ⟨⟨v, rfl⟩, eq_of_heq (Sigma.ext_iff.mp heq).2, rfl⟩

theorem MonoSCC.mem_carrier_self (T : Digraph V) (c : V → α) (v : V) :
    v ∈ (toMonoSCC T c v).carrier :=
  MonoSCC.mem_carrier_iff.mpr rfl

theorem MonoSCC.color_eq_of_mem {T : Digraph V} {c : V → α} {C : MonoSCC T c} {v : V}
    (hv : v ∈ C.carrier) : c v = C.1 :=
  congrArg Sigma.fst (MonoSCC.mem_carrier_iff.mp hv)

/-- Under color-feasibility, every terminal `s ∈ S` forms a singleton monochromatic SCC. -/
theorem monoSCC_carrier_eq_singleton_of_mem_S {T : Digraph V} {S : Set V} {c : V → α}
    (hfeas : IsColorFeasible T S c) {s : V} (hs : s ∈ S) :
    (toMonoSCC T c s).carrier = {s} := by
  ext v
  simp only [MonoSCC.carrier, Set.mem_image, Digraph.SCC.mem_carrier, toMonoSCC,
    Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ by subst h; exact ⟨⟨v, rfl⟩, rfl, rfl⟩⟩
  rintro ⟨⟨x, hx⟩, hscc, rfl⟩
  by_contra hne
  obtain ⟨h1, h2⟩ := Digraph.toSCC_eq_iff.mp hscc
  have hne' : (⟨x, hx⟩ : colorClass c (c s)) ≠ ⟨s, rfl⟩ := fun h ↦ hne (congrArg Subtype.val h)
  have ht1 := (reflTransGen_iff_eq_or_transGen.mp h1).resolve_left hne'.symm
  have ht2 := (reflTransGen_iff_eq_or_transGen.mp h2).resolve_left hne'
  exact (isSAcyclic_iff_forall_not_transGen.mp (hfeas (c s))) ⟨s, rfl⟩ hs (ht2.trans ht1)

/-- Multi-arc set of the loopless monochromatic-SCC contraction `T'` (`main.tex:1654-1657`). -/
def contractedMultiArcSet (T : Digraph V) (c : V → α) : Set (V × V) :=
  {e ∈ T.arcSet | toMonoSCC T c e.1 ≠ toMonoSCC T c e.2}

/-- Contracted terminal set `S' ⊆ MonoSCC T c` (`main.tex:1664, 1671`). -/
def contractedTerminals (T : Digraph V) (c : V → α) (S : Set V) : Set (MonoSCC T c) :=
  {C : MonoSCC T c | (C.carrier ∩ S).Nonempty}

/-- Residual loopless digraph on `MonoSCC T c` after deleting multi-arc subset `Z'`. -/
def contractedResidual (T : Digraph V) (c : V → α) (Z' : Set (V × V)) : Digraph (MonoSCC T c) where
  Adj C₁ C₂ :=
    C₁ ≠ C₂ ∧ ∃ u ∈ C₁.carrier, ∃ v ∈ C₂.carrier, T.Adj u v ∧ (u, v) ∉ Z'

@[simp, grind =] theorem contractedResidual_adj {T : Digraph V} {c : V → α} {Z' : Set (V × V)}
    {C₁ C₂ : MonoSCC T c} :
    (contractedResidual T c Z').Adj C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ u ∈ C₁.carrier, ∃ v ∈ C₂.carrier, T.Adj u v ∧ (u, v) ∉ Z' := .rfl

/-- A multi-arc subset `Z'` is a colorful `$S'$-feedback arc set` of the contracted instance `T'`
(`main.tex:1671-1678`). -/
def IsContractedColoredSFAS (T : Digraph V) (S : Set V) (c : V → α) (Z' : Set (V × V)) : Prop :=
  Z' ⊆ contractedMultiArcSet T c ∧ IsColorfulArcSet c Z' ∧
    IsSAcyclic (contractedResidual T c Z') (contractedTerminals T c S)

/-- Decision predicate for the monochromatic-SCC contracted instance `(T', S', k, q)`
(`main.tex:1677`). -/
def IsContractedColoredSubsetFASTYes (T : Digraph V) (S : Set V) (c : V → α) (k : ℤ) : Prop :=
  ∃ Z' : Set (V × V), Z'.Finite ∧ (Z'.ncard : ℤ) ≤ k ∧ IsContractedColoredSFAS T S c Z'

/-- **Concrete `Fin 3` counterexample to unguarded `\label{lem:equi}`** (`main.tex:1676-1678`):
on `T = Digraph.cycTournamentFinThree`, `S = {0}`, `q = 1`, `c = fun _ ↦ 0`, and `k = 0`, the
original instance `(T, S, c, 0)` is a No-instance (since `T[V_0] = T` contains the monochromatic
`$S$-cycle` `[0, 1, 2]`), whereas contracting monochromatic SCCs without self-loops yields a
1-vertex loopless quotient that is a Yes-instance with `Z' = ∅`. -/
theorem not_lem_equi_unguarded_fin_three :
    let T := Digraph.cycTournamentFinThree
    let S : Set (Fin 3) := {0}
    let c : Fin 3 → Fin 1 := fun _ ↦ 0
    T.IsTournament ∧ ¬ IsColoredSubsetFASTYes T S c 0 ∧
      IsContractedColoredSubsetFASTYes T S c 0 := by
  dsimp only
  refine ⟨Digraph.isTournament_cycTournamentFinThree, ?_, ?_⟩
  · rintro ⟨F, -, -, ⟨-, hacyc⟩, hcol⟩
    have hFempty : F = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ hcol h rfl
    subst hFempty; rw [reverseArcs_empty, isSAcyclic_iff_forall_not_transGen] at hacyc
    exact hacyc 0 (Set.mem_singleton 0)
      (((TransGen.single (by decide : Digraph.cycTournamentFinThree.Adj 0 1)).tail
        (by decide : Digraph.cycTournamentFinThree.Adj 1 2)).tail
        (by decide : Digraph.cycTournamentFinThree.Adj 2 0))
  · refine ⟨∅, Set.finite_empty, by simp, Set.empty_subset _, isColorfulArcSet_empty _, ?_⟩
    have hsub : Subsingleton (MonoSCC Digraph.cycTournamentFinThree
        (fun _ : Fin 3 ↦ (0 : Fin 1))) :=
      ⟨fun ⟨i₁, K₁⟩ ⟨i₂, K₂⟩ ↦ by
        obtain rfl : i₁ = i₂ := Subsingleton.elim i₁ i₂
        refine Sigma.ext rfl (heq_of_eq ?_)
        obtain ⟨u, hu⟩ := Digraph.SCC.carrier_nonempty K₁
        obtain ⟨v, hv⟩ := Digraph.SCC.carrier_nonempty K₂
        have hsc :=
          Digraph.isStronglyConnected_iff.mp Digraph.isStronglyConnected_cycTournamentFinThree
        have hlift : ∀ {a b : Fin 3}, ReflTransGen Digraph.cycTournamentFinThree.Adj a b →
            ∀ (ha : a ∈ colorClass (fun _ : Fin 3 ↦ (0 : Fin 1)) i₁)
              (hb : b ∈ colorClass (fun _ : Fin 3 ↦ (0 : Fin 1)) i₁),
              ReflTransGen (Digraph.cycTournamentFinThree.induce
                (colorClass (fun _ : Fin 3 ↦ (0 : Fin 1)) i₁)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b hab
          induction hab with
          | refl => intro _ _; exact .refl
          | @tail m n _ hmn ih =>
            intro ha _; exact (ih ha (Subsingleton.elim 0 i₁)).tail (Digraph.induce_adj.mpr hmn)
        exact hu.symm.trans ((Digraph.toSCC_eq_iff.mpr
          ⟨hlift (hsc u.1 v.1) u.2 v.2, hlift (hsc v.1 u.1) v.2 u.2⟩).trans hv)⟩
    rw [isSAcyclic_iff_forall_not_transGen]; intro C _ htr
    rcases TransGen.head'_iff.mp htr with ⟨C', hstep, -⟩
    exact hstep.1 (Subsingleton.elim C C')

/-- Set-level equivalence for monochromatic-SCC contraction under `IsColorFeasible`
(`\label{lem:equi}`, `main.tex:1676-1685`). -/
theorem isColoredSFeedbackArcSet_iff_isContractedColoredSFAS {T : Digraph V} (hT : T.IsLoopless)
    {S : Set V} {c : V → α} (hfeas : IsColorFeasible T S c) {F : Set (V × V)} :
    IsColoredSFeedbackArcSet T S c F ↔ IsContractedColoredSFAS T S c F := by
  constructor
  · rintro ⟨⟨hFsub, hFacyc⟩, hFcol⟩
    refine ⟨fun e he ↦ ⟨hFsub he, fun h ↦ hFcol he (congrArg Sigma.fst h)⟩, hFcol, ?_⟩
    rw [isSAcyclic_iff_forall_not_transGen]; intro C₀ ⟨s, hsC₀, hsS⟩ htr
    have hintra : ∀ {C : MonoSCC T c} {x y : V}, x ∈ C.carrier → y ∈ C.carrier →
        ReflTransGen (deleteArcs T F).Adj x y := by
      rintro ⟨i, K⟩ x y ⟨x', hx', rfl⟩ ⟨y', hy', rfl⟩
      have hreach := Digraph.SCC.reflTransGen_of_mem_carrier hx' hy'; clear hx' hy'
      induction hreach with
      | refl => exact .refl
      | @tail b d _ hbd ih =>
        exact ih.tail ⟨Digraph.induce_adj.mp hbd, fun hmem ↦ hFcol hmem (b.2.trans d.2.symm)⟩
    have hlift_step : ∀ {C₁ C₂ : MonoSCC T c}, (contractedResidual T c F).Adj C₁ C₂ →
        ∀ {x y : V}, x ∈ C₁.carrier → y ∈ C₂.carrier → TransGen (deleteArcs T F).Adj x y := by
      intro C₁ C₂ ⟨_, u, hu, v, hv, huv, huvF⟩ x y hx hy
      have h1 : TransGen (deleteArcs T F).Adj x v := TransGen.tail' (hintra hx hu) ⟨huv, huvF⟩
      have h2 : ReflTransGen (deleteArcs T F).Adj v y := hintra hv hy
      clear hy; induction h2 with
      | refl => exact h1
      | tail _ hstep ih => exact ih.tail hstep
    have hlift : ∀ {C₁ C₂ : MonoSCC T c}, TransGen (contractedResidual T c F).Adj C₁ C₂ →
        ∀ {x y : V}, x ∈ C₁.carrier → y ∈ C₂.carrier → TransGen (deleteArcs T F).Adj x y := by
      intro C₁ C₂ h12; induction h12 with
      | single h => exact fun hx hy ↦ hlift_step h hx hy
      | @tail B D _ hBD ih =>
        intro x y hx hy; obtain ⟨z, hz⟩ := Digraph.SCC.carrier_nonempty B.2
        exact (ih hx ⟨z, hz, rfl⟩).trans (hlift_step hBD ⟨z, hz, rfl⟩ hy)
    exact (isSAcyclic_iff_forall_not_transGen.mp hFacyc) s hsS (hlift htr hsC₀ hsC₀)
  · rintro ⟨hFmulti, hFcol, hFacyc⟩
    refine ⟨⟨fun e he ↦ (hFmulti he).1, ?_⟩, hFcol⟩
    rw [isSAcyclic_iff_forall_not_transGen]; intro s hs htr
    rcases TransGen.head'_iff.mp htr with ⟨w, hsw, hws⟩
    have hproj : ∀ {a b : V}, ReflTransGen (deleteArcs T F).Adj a b →
        ReflTransGen (contractedResidual T c F).Adj (toMonoSCC T c a) (toMonoSCC T c b) := by
      intro a b hab; induction hab with
      | refl => exact .refl
      | @tail x y _ hxy ih =>
        by_cases hsame : toMonoSCC T c x = toMonoSCC T c y
        · rwa [← hsame]
        · exact ih.tail ⟨hsame, x, MonoSCC.mem_carrier_self T c x,
            y, MonoSCC.mem_carrier_self T c y, hxy.1, hxy.2⟩
    have hne : toMonoSCC T c s ≠ toMonoSCC T c w := fun heq ↦ by
      have hw : w ∈ (toMonoSCC T c s).carrier := MonoSCC.mem_carrier_iff.mpr heq.symm
      rw [monoSCC_carrier_eq_singleton_of_mem_S hfeas hs, Set.mem_singleton_iff] at hw
      exact hT s (hw ▸ hsw.1)
    exact (isSAcyclic_iff_forall_not_transGen.mp hFacyc) (toMonoSCC T c s)
      ⟨s, MonoSCC.mem_carrier_self T c s, hs⟩
      (TransGen.head' ⟨hne, s, MonoSCC.mem_carrier_self T c s,
        w, MonoSCC.mem_carrier_self T c w, hsw.1, hsw.2⟩ (hproj hws))

/-- **Repaired contraction equivalence** (`\label{lem:equi}`, `main.tex:1676-1685`):
for any loopless digraph `T` and color-feasible coloring `c`, `(T, S, c, k)` is a Yes-instance of
`Colorful Subset-FAST` if and only if its monochromatic-SCC contraction `(T', S', c', k)` is a
Yes-instance. -/
theorem lem_equi_of_colorFeasible {T : Digraph V} (hT : T.IsLoopless) {S : Set V} {c : V → α}
    (hfeas : IsColorFeasible T S c) {k : ℤ} :
    IsColoredSubsetFASTYes T S c k ↔ IsContractedColoredSubsetFASTYes T S c k := by
  rw [isColoredSubsetFASTYes_iff_exists_del hT]
  exact exists_congr fun F ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    isColoredSFeedbackArcSet_iff_isContractedColoredSFAS hT hfeas

/-- Unconditional equivalence combining `obs_color1` and `lem_equi_of_colorFeasible`. -/
theorem isColoredSubsetFASTYes_iff_feasible_and_contracted {T : Digraph V} (hT : T.IsLoopless)
    {S : Set V} {c : V → α} {k : ℤ} :
    IsColoredSubsetFASTYes T S c k ↔
      IsColorFeasible T S c ∧ IsContractedColoredSubsetFASTYes T S c k :=
  ⟨fun h ↦ let hf := obs_color1 ((isColoredSubsetFASTYes_iff_exists_del hT).mp h).choose_spec.2.2
    ⟨hf, (lem_equi_of_colorFeasible hT hf).mp h⟩,
    fun ⟨hf, hc⟩ ↦ (lem_equi_of_colorFeasible hT hf).mpr hc⟩

end MonochromaticSCCContraction

/-! ### 5. Universal `(n, k, ⌈2√k⌉)`-Coloring Families (`prop:uni`) and Explicit Kernel Family -/

section UniversalColoringFamilies

/-- Computable integer ceiling `⌈√k⌉`. -/
def ceilSqrt (k : ℕ) : ℕ :=
  if k = 0 then 0 else Nat.sqrt (k - 1) + 1

/-- Computable integer ceiling `⌈2√k⌉`. -/
def ceilTwoSqrt (k : ℕ) : ℕ :=
  if k = 0 then 0 else Nat.sqrt (4 * k - 1) + 1

/-- Computable integer ceiling `⌈√(8k)⌉`. -/
def ceilSqrtEightMul (k : ℕ) : ℕ :=
  if k = 0 then 0 else Nat.sqrt (8 * k - 1) + 1

private lemma ceilSqrt_nat_eq (a : ℕ) :
    (if a = 0 then 0 else Nat.sqrt (a - 1) + 1) = Nat.ceil (Real.sqrt (a : ℝ)) := by
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, ↓reduceIte]
    set s := Nat.sqrt (a - 1)
    have hs1 : s ^ 2 ≤ a - 1 := by simpa [sq] using Nat.sqrt_le (a - 1)
    have hs2 : a - 1 < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (a - 1)
    symm; rw [Nat.ceil_eq_iff (Nat.succ_ne_zero s)]
    refine ⟨?_, ?_⟩
    · rw [Nat.succ_sub_one, Real.lt_sqrt (Nat.cast_nonneg s)]
      exact_mod_cast (show s ^ 2 < a by omega)
    · rw [Real.sqrt_le_left (by positivity)]
      exact_mod_cast (show a ≤ (s + 1) ^ 2 by omega)

/-- Exact identity `ceilSqrt k = Nat.ceil (Real.sqrt k)`. -/
theorem ceilSqrt_eq (k : ℕ) : ceilSqrt k = Nat.ceil (Real.sqrt (k : ℝ)) :=
  ceilSqrt_nat_eq k

/-- Exact identity `ceilTwoSqrt k = Nat.ceil (2 * Real.sqrt k)`. -/
theorem ceilTwoSqrt_eq (k : ℕ) : ceilTwoSqrt k = Nat.ceil (2 * Real.sqrt (k : ℝ)) := by
  have h4 : (if k = 0 then 0 else Nat.sqrt (4 * k - 1) + 1) =
      if 4 * k = 0 then 0 else Nat.sqrt (4 * k - 1) + 1 := by
    by_cases hk : k = 0 <;> simp [hk]
  rw [ceilTwoSqrt, h4, ceilSqrt_nat_eq (4 * k)]
  congr 1; push_cast
  rw [show (4 : ℝ) * (k : ℝ) = (2 : ℝ) ^ 2 * (k : ℝ) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Exact identity `ceilSqrtEightMul k = Nat.ceil (Real.sqrt (8 * k))`. -/
theorem ceilSqrtEightMul_eq (k : ℕ) :
    ceilSqrtEightMul k = Nat.ceil (Real.sqrt (8 * (k : ℝ))) := by
  have h8 : (if k = 0 then 0 else Nat.sqrt (8 * k - 1) + 1) =
      if 8 * k = 0 then 0 else Nat.sqrt (8 * k - 1) + 1 := by
    by_cases hk : k = 0 <;> simp [hk]
  rw [ceilSqrtEightMul, h8, ceilSqrt_nat_eq (8 * k)]; push_cast; rfl

/-- Sharp color-budget identity `⌈√k⌉ + ⌊k / ⌈√k⌉⌋ ≤ ⌈2√k⌉` for every `k ≥ 1`. -/
theorem ceilSqrt_add_div_le_ceilTwoSqrt {k : ℕ} (hk : 1 ≤ k) :
    ceilSqrt k + k / ceilSqrt k ≤ ceilTwoSqrt k := by
  have hk0 : k ≠ 0 := by omega
  simp only [ceilSqrt, ceilTwoSqrt, hk0, ↓reduceIte]
  set s := Nat.sqrt (k - 1)
  have hs1 : s ^ 2 ≤ k - 1 := by simpa [sq] using Nat.sqrt_le (k - 1)
  have hs2 : k - 1 < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (k - 1)
  have hk_lo : s ^ 2 + 1 ≤ k := by omega
  have hk_hi : k ≤ (s + 1) ^ 2 := by omega
  have hgoal : s + k / (s + 1) ≤ Nat.sqrt (4 * k - 1) := by
    rw [Nat.le_sqrt]
    rcases le_or_gt k (s * (s + 1)) with hle | hgt
    · have hdiv : k / (s + 1) ≤ s := Nat.div_le_of_le_mul (by linarith)
      have h1 : s + k / (s + 1) ≤ 2 * s := by omega
      have h2 := Nat.mul_le_mul h1 h1
      have h3 : (2 * s) * (2 * s) = 4 * s ^ 2 := by ring
      omega
    · have hdiv : k / (s + 1) ≤ s + 1 := Nat.div_le_of_le_mul (by nlinarith)
      have h1 : s + k / (s + 1) ≤ 2 * s + 1 := by omega
      have h2 := Nat.mul_le_mul h1 h1
      have h3 : (2 * s + 1) * (2 * s + 1) + 3 ≤ 4 * k := by nlinarith
      omega
  omega

/-- A finite family `ℱ` of colorings `Fin n → Fin q` is a universal `(n, k, q)`-coloring family
(`main.tex:1819-1820`) if every simple graph on `Fin n` with at most `k` edges is properly colored
by at least one `f ∈ ℱ`. -/
def IsUniversalColoringFamily (n k q : ℕ) (ℱ : Finset (Fin n → Fin q)) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard ≤ k →
    ∃ f ∈ ℱ, ∀ u v : Fin n, G.Adj u v → f u ≠ f v

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at h1; linarith
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_le_log (Real.exp_pos _) h2

private lemma card_graphs_le_edges_le_pow {n k : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ G.edgeSet.ncard ≤ k).card ≤ n ^ (2 * k) := by
  classical
  have hq : ∀ e : Sym2 (Fin n), s((Quot.out e).1, (Quot.out e).2) = e := fun e ↦ Quot.out_eq e
  let toGraph : (Fin k → Fin n × Fin n) → SimpleGraph (Fin n) := fun t ↦
    SimpleGraph.fromEdgeSet (Finset.univ.image (fun i : Fin k ↦ s((t i).1, (t i).2)) : Set _)
  have hsub : (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ G.edgeSet.ncard ≤ k) ⊆
      Finset.univ.image toGraph := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hG ⊢
    let L := G.edgeFinset.toList
    have hLlen : L.length ≤ k := by
      simpa [L, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] using hG
    let t : Fin k → Fin n × Fin n := fun i ↦
      if hi : i.val < L.length then Quot.out (L[i.val]'hi) else (⟨0, by omega⟩, ⟨0, by omega⟩)
    refine ⟨t, ?_⟩
    ext u v
    simp only [toGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨i, hi_eq⟩, huv⟩ ↦ ?_, fun huv ↦ ?_⟩
    · by_cases hi : i.val < L.length
      · simp only [t, hi, ↓reduceDIte, hq] at hi_eq
        exact SimpleGraph.mem_edgeFinset.mp (hi_eq ▸ Finset.mem_toList.mp (List.getElem_mem hi))
      · simp only [t, hi, ↓reduceDIte] at hi_eq
        rcases Sym2.eq_iff.mp hi_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl huv
    · have he_mem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr he_mem)
      refine ⟨⟨⟨j, lt_of_lt_of_le hj hLlen⟩, ?_⟩, G.ne_of_adj huv⟩
      dsimp only [t]; simp only [show j < L.length from hj, ↓reduceDIte, hq]; exact hj_eq
  calc (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ G.edgeSet.ncard ≤ k).card
      ≤ (Finset.univ.image toGraph).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin k → Fin n × Fin n)).card := Finset.card_image_le
    _ = (n * n) ^ k := by simp [Fintype.card_prod]
    _ = n ^ (2 * k) := by rw [← sq, ← pow_mul]

private lemma exists_hitting_set_of_fraction {α β : Type*}
    (A : Finset α) (hAne : A.Nonempty) (R : Finset β) (hit : α → β → Prop)
    [∀ a b, Decidable (hit a b)] {p : ℝ} (hp1 : p ≤ 1)
    (hfrac : ∀ b ∈ R, (A.card : ℝ) * p ≤ ((A.filter fun a ↦ hit a b).card : ℝ)) :
    ∀ (m : ℕ), (R.card : ℝ) * (1 - p) ^ m < 1 →
      ∃ ℱ ⊆ A, ℱ.card ≤ m ∧ ∀ b ∈ R, ∃ a ∈ ℱ, hit a b := by
  classical
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  intro m; induction m generalizing R with
  | zero =>
    intro hlt; simp only [pow_zero, mul_one] at hlt
    have hRlt : R.card < 1 := by exact_mod_cast hlt
    have hRe : R = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨∅, Finset.empty_subset _, by simp, fun b hb ↦ by simp [hRe] at hb⟩
  | succ m ih =>
    intro hlt
    by_cases hRe : R = ∅
    · exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, fun b hb ↦ by simp [hRe] at hb⟩
    · have hdouble : (R.card : ℝ) * ((A.card : ℝ) * p) ≤
          ∑ a ∈ A, ((R.filter fun b ↦ hit a b).card : ℝ) :=
        calc (R.card : ℝ) * ((A.card : ℝ) * p) = ∑ _b ∈ R, ((A.card : ℝ) * p) := by simp
          _ ≤ ∑ b ∈ R, ((A.filter fun a ↦ hit a b).card : ℝ) := Finset.sum_le_sum hfrac
          _ = ∑ a ∈ A, ((R.filter fun b ↦ hit a b).card : ℝ) := by
              simp_rw [← Nat.cast_sum]; congr 1; simp_rw [Finset.card_filter]; exact Finset.sum_comm
      obtain ⟨a₀, ha₀A, ha₀max⟩ := A.exists_max_image (fun a ↦ (R.filter fun b ↦ hit a b).card) hAne
      have ha₀_ge : (R.card : ℝ) * p ≤ ((R.filter fun b ↦ hit a₀ b).card : ℝ) :=
        le_of_mul_le_mul_left (by
          have hsum_le : ∑ a ∈ A, ((R.filter fun b ↦ hit a b).card : ℝ) ≤
              (A.card : ℝ) * ((R.filter fun b ↦ hit a₀ b).card : ℝ) :=
            (Finset.sum_le_sum fun a ha ↦ Nat.cast_le.mpr (ha₀max a ha)).trans_eq (by simp)
          linarith [hdouble.trans hsum_le]) hApos
      let R' := R.filter fun b ↦ ¬ hit a₀ b
      have hR'_card : (R'.card : ℝ) ≤ (R.card : ℝ) * (1 - p) := by
        have hpart : ((R.filter fun b ↦ hit a₀ b).card : ℝ) + (R'.card : ℝ) = (R.card : ℝ) := by
          exact_mod_cast Finset.card_filter_add_card_filter_not (s := R) (p := hit a₀)
        linarith
      have hlt' : (R'.card : ℝ) * (1 - p) ^ m < 1 := by
        have h1 := mul_le_mul_of_nonneg_right hR'_card
          (pow_nonneg (show (0 : ℝ) ≤ 1 - p by linarith) m)
        rw [show ((R.card : ℝ) * (1 - p)) * (1 - p) ^ m = (R.card : ℝ) * (1 - p) ^ (m + 1) by
          rw [pow_succ']; ring] at h1
        linarith
      obtain ⟨ℱ', hℱ'sub, hℱ'card, hℱ'hit⟩ :=
        ih R' (fun b hb ↦ hfrac b (Finset.mem_filter.mp hb).1) hlt'
      refine ⟨insert a₀ ℱ', Finset.insert_subset_iff.mpr ⟨ha₀A, hℱ'sub⟩,
        (Finset.card_insert_le a₀ ℱ').trans (Nat.succ_le_succ hℱ'card), fun b hb ↦ ?_⟩
      by_cases hhit : hit a₀ b
      · exact ⟨a₀, Finset.mem_insert_self a₀ ℱ', hhit⟩
      · obtain ⟨a, ha, hab⟩ := hℱ'hit b (Finset.mem_filter.mpr ⟨hb, hhit⟩)
        exact ⟨a, Finset.mem_insert_of_mem ha, hab⟩

/-- **Existence of universal `(n, k, ⌈2√k⌉)`-coloring families** (`\label{prop:uni}`,
`main.tex:1819-1823`, Cygan et al. Theorem 5.28): for all `n, k ≥ 1`, there exists a universal
`(n, k, ⌈2√k⌉)`-coloring family `ℱ` of size at most
`2^(10 √k log(k + 2)) * (Nat.log 2 n + 1)`. -/
theorem exists_universalColoringFamily {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ ℱ : Finset (Fin n → Fin (Nat.ceil (2 * Real.sqrt (k : ℝ)))),
      IsUniversalColoringFamily n k (Nat.ceil (2 * Real.sqrt (k : ℝ))) ℱ ∧
      (ℱ.card : ℝ) ≤ (2 : ℝ) ^ (10 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) *
        ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
  classical
  set q := Nat.ceil (2 * Real.sqrt (k : ℝ))
  have hq_pos : 0 < q := Nat.ceil_pos.mpr (by positivity)
  let p : ℝ := (2 : ℝ) ^ (-(2 * Real.sqrt (k : ℝ)))
  have hp0 : 0 < p := Real.rpow_pos_of_pos (by norm_num) _
  have hp1 : p ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  let R : Finset (SimpleGraph (Fin n)) := Finset.univ.filter fun G ↦ G.edgeSet.ncard ≤ k
  let A : Finset (Fin n → Fin q) := Finset.univ
  have hfrac : ∀ G ∈ R, (A.card : ℝ) * p ≤
      ((A.filter fun f ↦ ∀ u v : Fin n, G.Adj u v → f u ≠ f v).card : ℝ) := fun G hG ↦ by
    have hG' : G.edgeFinset.card ≤ k := by
      simpa [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] using (Finset.mem_filter.mp hG).2
    rw [show (A.card : ℝ) = (q : ℝ) ^ Fintype.card (Fin n) by simp [A],
      ← le_div_iff₀' (pow_pos (Nat.cast_pos.mpr hq_pos) _)]
    simpa [properColoringFinset, A] using properColoring_prob_ge_two_neg_two_sqrt G hk hG'
  let X : ℝ := (2 : ℝ) ^ (2 * Real.sqrt (k : ℝ)) * (2 * (k : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ))
  set M : ℕ := Nat.floor X + 1
  have hMp_gt : 2 * (k : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) < (M : ℝ) * p := by
    have hpinv : (2 : ℝ) ^ (2 * Real.sqrt (k : ℝ)) * p = 1 := by
      simp only [p, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
    have hmul := mul_lt_mul_of_pos_right
      (show X < (M : ℝ) by simpa [M] using Nat.lt_floor_add_one X) hp0
    have hlhs : X * p = 2 * (k : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
      dsimp only [X]; rw [mul_comm ((2 : ℝ) ^ _) _, mul_assoc, hpinv, mul_one]
    linarith
  have hlogn : Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    have hlog2_lt : Real.log (2 : ℝ) < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega))
              (by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) n).le)
      _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2_lt.le (Nat.cast_nonneg _)
      _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) := mul_one _
  have hlt : (R.card : ℝ) * (1 - p) ^ M < 1 := by
    have hR_le : (R.card : ℝ) ≤ (n : ℝ) ^ (2 * k) := by
      exact_mod_cast card_graphs_le_edges_le_pow (k := k) hn
    have hstep_exp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have h1mp : (1 - p) ^ M ≤ Real.exp (-((M : ℝ) * p)) :=
      (pow_le_pow_left₀ (by linarith) hstep_exp M).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    have hn_pow : (n : ℝ) ^ (2 * k) = Real.exp (2 * (k : ℝ) * Real.log (n : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega))]
      push_cast; ring_nf
    calc (R.card : ℝ) * (1 - p) ^ M
        ≤ (n : ℝ) ^ (2 * k) * Real.exp (-((M : ℝ) * p)) :=
          mul_le_mul hR_le h1mp (pow_nonneg (by linarith) M) (by positivity)
      _ = Real.exp (2 * (k : ℝ) * Real.log (n : ℝ) - (M : ℝ) * p) := by
          rw [hn_pow, ← Real.exp_add]; ring_nf
      _ < Real.exp 0 := Real.exp_strictMono (by
          have := mul_le_mul_of_nonneg_left hlogn (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
          linarith)
      _ = 1 := Real.exp_zero
  obtain ⟨ℱ, -, hℱcard, hℱhit⟩ := exists_hitting_set_of_fraction A
    ⟨fun _ ↦ ⟨0, hq_pos⟩, Finset.mem_univ _⟩ R (fun f G ↦ ∀ u v : Fin n, G.Adj u v → f u ≠ f v)
    hp1 hfrac M hlt
  refine ⟨ℱ, fun G hG ↦ hℱhit G (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩), ?_⟩
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_ge : (1 / 2 : ℝ) ≤ Real.log ((k : ℝ) + 2) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith))
  have hsqrtk_ge : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; simpa using hk_ge1
  have htwo_k_le : 2 * (k : ℝ) ≤ (2 : ℝ) ^ (4 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) := by
    have hlog_step : Real.log (((k : ℝ) + 2) ^ 2) ≤
        4 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2) * Real.log 2 := by
      rw [Real.log_pow]; push_cast
      have h1 : (2 : ℝ) ≤ 4 * Real.sqrt (k : ℝ) * Real.log 2 := by nlinarith [half_le_log_two]
      nlinarith
    calc 2 * (k : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
      _ = Real.exp (Real.log (((k : ℝ) + 2) ^ 2)) :=
          (Real.exp_log (pow_pos (by linarith : (0 : ℝ) < (k : ℝ) + 2) 2)).symm
      _ ≤ Real.exp (4 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2) * Real.log 2) :=
          Real.exp_le_exp.mpr hlog_step
      _ = (2 : ℝ) ^ (4 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hprod : (2 : ℝ) ^ (2 * Real.sqrt (k : ℝ)) * (2 * (k : ℝ)) ≤
      (2 : ℝ) ^ (8 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) := by
    have hpow1 : (2 : ℝ) ^ (2 * Real.sqrt (k : ℝ)) ≤
        (2 : ℝ) ^ (4 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    exact (mul_le_mul hpow1 htwo_k_le (by positivity) (by positivity)).trans_eq
      (by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf)
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) :=
    Real.one_le_rpow (by norm_num) (by nlinarith)
  have hlog2_ge1 : (1 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have h2mul : 2 * (2 : ℝ) ^ (8 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) ≤
      (2 : ℝ) ^ (10 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (8 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) =
      (2 : ℝ) ^ (1 + 8 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ (10 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) *
      ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    have hfl : (Nat.floor X : ℝ) ≤ X := Nat.floor_le (by positivity)
    have hstep1 := mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg (Nat.log 2 n + 1))
    have hstep2 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) *
        ((Nat.log 2 n + 1 : ℕ) : ℝ) := by nlinarith
    calc (M : ℝ) = (Nat.floor X : ℝ) + 1 := by simp only [M, Nat.cast_add, Nat.cast_one]
      _ ≤ (2 * (2 : ℝ) ^ (8 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2))) *
            ((Nat.log 2 n + 1 : ℕ) : ℝ) := by dsimp only [X] at hfl; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h2mul (Nat.cast_nonneg _)
  exact (Nat.cast_le.mpr hℱcard).trans hM_le

/-- Computable search for a prime `p` strictly greater than `m` (bounded by `2 * m` via Bertrand's
postulate when `1 ≤ m`). -/
def nextPrimeAbove (m : ℕ) : ℕ :=
  ((List.range (2 * m + 1)).find? fun p ↦ decide (m < p ∧ Nat.Prime p)).getD (2 * m + 1)

theorem nextPrimeAbove_spec {m : ℕ} (hm : 1 ≤ m) :
    Nat.Prime (nextPrimeAbove m) ∧ m < nextPrimeAbove m ∧ nextPrimeAbove m ≤ 2 * m := by
  obtain ⟨p₀, hp₀_pr, hp₀_gt, hp₀_le⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hex : ∃ p ∈ List.range (2 * m + 1), decide (m < p ∧ Nat.Prime p) = true :=
    ⟨p₀, List.mem_range.mpr (by omega), by simp [hp₀_gt, hp₀_pr]⟩
  obtain ⟨p, hp_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hp_pred := List.find?_some hp_eq
  simp only [decide_eq_true_eq] at hp_pred
  simp only [nextPrimeAbove, hp_eq, Option.getD_some]
  exact ⟨hp_pred.2, hp_pred.1,
    Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some hp_eq))⟩

/-- Coloring built from a 2-universal affine hash `(a * x + b) mod p` reduced modulo `q₁ = ⌈√k⌉`,
with at most `t = ⌊k / ⌈√k⌉⌋` vertices assigned distinct fresh colors `q₁ + j` (`k ≥ 1`). -/
def kernelAffineRecolor (n' k : ℕ) (hk : 1 ≤ k) (a b : ℕ)
    (overrides : Fin (k / ceilSqrt k) → Option (Fin n')) (x : Fin n') : Fin (ceilTwoSqrt k) :=
  let p := nextPrimeAbove n'
  let q₁ := ceilSqrt k
  have hbud : q₁ + k / q₁ ≤ ceilTwoSqrt k := ceilSqrt_add_div_le_ceilTwoSqrt hk
  have hq₁pos : 0 < q₁ := by
    simp only [q₁, ceilSqrt, show k ≠ 0 by omega, ↓reduceIte]; exact Nat.succ_pos _
  let hits := Finset.univ.filter fun j : Fin (k / q₁) ↦ overrides j = some x
  if hh : hits.Nonempty then
    ⟨q₁ + (hits.min' hh).val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hits.min' hh).isLt q₁) hbud⟩
  else
    ⟨((a * x.val + b) % p) % q₁,
      Nat.lt_of_lt_of_le (Nat.mod_lt _ hq₁pos) ((Nat.le_add_right q₁ (k / q₁)).trans hbud)⟩

/-- Explicit computable universal `(n', k, ⌈2√k⌉)`-coloring family on `Fin n'` using 2-universal
affine hashing `(a * x + b) mod p` (`1 ≤ a < p`, `0 ≤ b < p`) combined with all override tuples of
at most `⌊k / ⌈√k⌉⌋` recolored vertices. -/
def computeKernelUniversalColoringFamily (n' k : ℕ) : Finset (Fin n' → Fin (ceilTwoSqrt k)) :=
  if hk : 1 ≤ k then
    let p := nextPrimeAbove n'
    (((Finset.Ico 1 p) ×ˢ (Finset.range p)) ×ˢ
      (Finset.univ : Finset (Fin (k / ceilSqrt k) → Option (Fin n')))).image
        fun s ↦ kernelAffineRecolor n' k hk s.1.1 s.1.2 s.2
  else ∅

/-- Exact cardinality upper bound for `computeKernelUniversalColoringFamily`. -/
theorem computeKernelUniversalColoringFamily_card_le {n' k : ℕ} (hn' : 1 ≤ n') :
    (computeKernelUniversalColoringFamily n' k).card ≤
      4 * n' ^ 2 * (n' + 1) ^ (k / ceilSqrt k) := by
  by_cases hk : 1 ≤ k
  · simp only [computeKernelUniversalColoringFamily, hk, ↓reduceDIte]
    set p := nextPrimeAbove n'
    have hp_le : p ≤ 2 * n' := (nextPrimeAbove_spec hn').2.2
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_product, Nat.card_Ico, Finset.card_range, Finset.card_univ,
      Fintype.card_pi, Fintype.card_option, Fintype.card_fin, Finset.prod_const]
    exact Nat.mul_le_mul_right _
      (by have := Nat.mul_le_mul (show p - 1 ≤ 2 * n' by omega) hp_le; nlinarith)
  · simp [computeKernelUniversalColoringFamily, hk]

private lemma affine_hash_collision_card_le {n' p q₁ : ℕ} (hp : Nat.Prime p) (hnp : n' < p)
    {u v : Fin n'} (huv : u ≠ v) :
    (((Finset.Ico 1 p) ×ˢ (Finset.range p)).filter fun ab ↦
      ((ab.1 * u.val + ab.2) % p) % q₁ = ((ab.1 * v.val + ab.2) % p) % q₁).card ≤
      p * ((p - 1) / q₁) := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℕ × ℕ → ℕ × ℕ := fun ab ↦ ((ab.1 * u.val + ab.2) % p, (ab.1 * v.val + ab.2) % p)
  let target : Finset (ℕ × ℕ) :=
    ((Finset.range p) ×ˢ (Finset.range p)).filter fun y ↦ y.1 ≠ y.2 ∧ y.1 % q₁ = y.2 % q₁
  have huvz : (u.val : ZMod p) ≠ (v.val : ZMod p) := fun h ↦ by
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (u.isLt.trans hnp),
      Nat.mod_eq_of_lt (v.isLt.trans hnp)] at hval
    exact huv (Fin.ext hval)
  have hmaps : ∀ ab ∈ ((Finset.Ico 1 p) ×ˢ (Finset.range p)).filter (fun ab ↦
      ((ab.1 * u.val + ab.2) % p) % q₁ = ((ab.1 * v.val + ab.2) % p) % q₁), φ ab ∈ target := by
    intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hab
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)⟩,
      fun heq ↦ ?_, hab.2⟩
    have hz : ((a : ZMod p) * (u.val : ZMod p) + (b : ZMod p)) =
        ((a : ZMod p) * (v.val : ZMod p) + (b : ZMod p)) := by
      have hcast : (((a * u.val + b) % p : ℕ) : ZMod p) = (((a * v.val + b) % p : ℕ) : ZMod p) :=
        congrArg Nat.cast heq
      simpa [ZMod.natCast_mod] using hcast
    have ha0 : (a : ZMod p) ≠ 0 := fun h0 ↦ by
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a p).mp h0); omega
    exact huvz (mul_left_cancel₀ ha0 (add_right_cancel hz))
  have hinj : Set.InjOn φ (((Finset.Ico 1 p) ×ˢ (Finset.range p)).filter (fun ab ↦
      ((ab.1 * u.val + ab.2) % p) % q₁ = ((ab.1 * v.val + ab.2) % p) % q₁) : Set _) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
      Finset.mem_range] at h₁ h₂
    have heq1 : (a₁ : ZMod p) * (u.val : ZMod p) + (b₁ : ZMod p) =
        (a₂ : ZMod p) * (u.val : ZMod p) + (b₂ : ZMod p) := by
      simpa [φ, ZMod.natCast_mod] using congrArg (fun x : ℕ × ℕ ↦ (x.1 : ZMod p)) hφ
    have heq2 : (a₁ : ZMod p) * (v.val : ZMod p) + (b₁ : ZMod p) =
        (a₂ : ZMod p) * (v.val : ZMod p) + (b₂ : ZMod p) := by
      simpa [φ, ZMod.natCast_mod] using congrArg (fun x : ℕ × ℕ ↦ (x.2 : ZMod p)) hφ
    have ha_eq : (a₁ : ZMod p) = (a₂ : ZMod p) := sub_eq_zero.mp
      ((mul_eq_zero.mp (show ((a₁ : ZMod p) - (a₂ : ZMod p)) *
        ((u.val : ZMod p) - (v.val : ZMod p)) = 0 by linear_combination heq1 - heq2)).resolve_right
        (sub_ne_zero.mpr huvz))
    have hb_eq : (b₁ : ZMod p) = (b₂ : ZMod p) := by
      linear_combination heq1 - ha_eq * (u.val : ZMod p)
    refine Prod.ext ?_ ?_
    · have := congrArg ZMod.val ha_eq
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h₁.1.1.2,
        Nat.mod_eq_of_lt h₂.1.1.2] at this
    · have := congrArg ZMod.val hb_eq
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h₁.1.2,
        Nat.mod_eq_of_lt h₂.1.2] at this
  have htarget_le : target.card ≤ p * ((p - 1) / q₁) := by
    have hfib : ∀ y₁ ∈ Finset.range p,
        ((Finset.range p).filter fun y₂ ↦ y₁ ≠ y₂ ∧ y₁ % q₁ = y₂ % q₁).card ≤ (p - 1) / q₁ := by
      intro y₁ hy₁; rw [Finset.mem_range] at hy₁
      let S := (Finset.range ((p - 1) / q₁ + 1)).erase (y₁ / q₁)
      have hcard_S : S.card = (p - 1) / q₁ := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right (show y₁ ≤ p - 1 by omega)))),
          Finset.card_range]; exact Nat.succ_sub_one _
      rw [← hcard_S]
      refine Finset.card_le_card_of_injOn (fun y₂ ↦ y₂ / q₁) ?_ ?_
      · intro y₂ hy₂
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hy₂
        refine Finset.mem_erase.mpr ⟨fun hdiv ↦ hy₂.2.1 ?_, Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right (show y₂ ≤ p - 1 by omega)))⟩
        dsimp only at hdiv
        have h1 := Nat.div_add_mod y₁ q₁; have h2 := Nat.div_add_mod y₂ q₁
        rw [← hdiv, hy₂.2.2] at h1; omega
      · intro a ha b hb hab; dsimp only at hab
        have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        have h1 := Nat.div_add_mod a q₁; have h2 := Nat.div_add_mod b q₁
        rw [hab, ha'.2.symm.trans hb'.2] at h1; omega
    have hsum' : target.card = ∑ y₁ ∈ Finset.range p,
        ((Finset.range p).filter fun y₂ ↦ y₁ ≠ y₂ ∧ y₁ % q₁ = y₂ % q₁).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range p)
        (fun y hy ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hy).1).1)]
      refine Finset.sum_congr rfl fun y₁ hy₁ ↦ Finset.card_bij (fun y _ ↦ y.2)
        (fun y hy ↦ by simp only [Finset.mem_filter, Finset.mem_product] at hy
                       exact Finset.mem_filter.mpr ⟨hy.1.1.2, hy.2 ▸ hy.1.2⟩)
        (fun a ha b hb hab ↦ Prod.ext ((Finset.mem_filter.mp ha).2.trans
          (Finset.mem_filter.mp hb).2.symm) hab)
        (fun y₂ hy₂ ↦ ⟨(y₁, y₂), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hy₁, (Finset.mem_filter.mp hy₂).1⟩,
            (Finset.mem_filter.mp hy₂).2⟩, rfl⟩, rfl⟩)
    rw [hsum']
    exact (Finset.sum_le_sum hfib).trans_eq (by simp [Finset.sum_const, Finset.card_range])
  exact (Finset.card_le_card_of_injOn φ hmaps hinj).trans htarget_le

/-- Correctness of the explicit computable family `computeKernelUniversalColoringFamily`:
for all `n', k ≥ 1`, it is a universal `(n', k, ⌈2√k⌉)`-coloring family. -/
theorem computeKernelUniversalColoringFamily_spec {n' k : ℕ} (hn' : 1 ≤ n') (hk : 1 ≤ k) :
    IsUniversalColoringFamily n' k (ceilTwoSqrt k)
      (computeKernelUniversalColoringFamily n' k) := by
  classical
  intro G hG
  set p := nextPrimeAbove n' with hp_def
  set q₁ := ceilSqrt k with hq₁_def
  set t := k / q₁ with ht_def
  obtain ⟨hp_pr, hnp, -⟩ := nextPrimeAbove_spec hn'
  rw [← hp_def] at hp_pr hnp
  have hq₁_pos : 1 ≤ q₁ := by
    simp only [hq₁_def, ceilSqrt, show k ≠ 0 by omega, ↓reduceIte]; exact Nat.succ_pos _
  have hEcard : G.edgeFinset.card ≤ k := by rwa [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  let seeds := (Finset.Ico 1 p) ×ˢ (Finset.range p)
  let baseCol : ℕ × ℕ → Fin n' → ℕ := fun ab x ↦ ((ab.1 * x.val + ab.2) % p) % q₁
  let monoEdges : ℕ × ℕ → Finset (Sym2 (Fin n')) := fun ab ↦
    G.edgeFinset.filter fun e ↦
      Sym2.lift ⟨fun u v ↦ baseCol ab u = baseCol ab v, fun _ _ ↦ propext eq_comm⟩ e
  have hsum_le : ∑ ab ∈ seeds, (monoEdges ab).card ≤ k * p * ((p - 1) / q₁) := by
    have hswap : ∑ ab ∈ seeds, (monoEdges ab).card = ∑ e ∈ G.edgeFinset, (seeds.filter fun ab ↦
        Sym2.lift ⟨fun u v ↦ baseCol ab u = baseCol ab v, fun _ _ ↦ propext eq_comm⟩ e).card := by
      simp_rw [monoEdges, Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    have hedge : ∀ e ∈ G.edgeFinset, (seeds.filter fun ab ↦
        Sym2.lift ⟨fun u v ↦ baseCol ab u = baseCol ab v, fun _ _ ↦ propext eq_comm⟩ e).card ≤
        p * ((p - 1) / q₁) := fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        convert affine_hash_collision_card_le (q₁ := q₁) hp_pr hnp
          (G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he))
        simp [baseCol]
    calc ∑ e ∈ G.edgeFinset, _
        ≤ ∑ _e ∈ G.edgeFinset, (p * ((p - 1) / q₁)) := Finset.sum_le_sum hedge
      _ = G.edgeFinset.card * (p * ((p - 1) / q₁)) := by simp
      _ ≤ k * (p * ((p - 1) / q₁)) := Nat.mul_le_mul_right _ hEcard
      _ = k * p * ((p - 1) / q₁) := by ring
  have hstrict : k * p * ((p - 1) / q₁) < (t + 1) * seeds.card := by
    rw [show seeds.card = (p - 1) * p by simp [seeds, Finset.card_product]]
    have hk_lt : k < q₁ * (t + 1) := by
      have h := Nat.lt_div_mul_add (a := k) (b := q₁) (by omega)
      rw [mul_add, mul_one, mul_comm q₁ t]; exact h
    have hp1_pos : 0 < p - 1 := by have := hp_pr.two_le; omega
    have hcancel : k * ((p - 1) / q₁) < (t + 1) * (p - 1) := Nat.lt_of_mul_lt_mul_left (a := q₁) <|
      calc q₁ * (k * ((p - 1) / q₁)) = k * (q₁ * ((p - 1) / q₁)) := by ring
        _ ≤ k * (p - 1) := Nat.mul_le_mul_left k (Nat.mul_div_le (p - 1) q₁)
        _ < (q₁ * (t + 1)) * (p - 1) := Nat.mul_lt_mul_of_pos_right hk_lt hp1_pos
        _ = q₁ * ((t + 1) * (p - 1)) := by ring
    have := Nat.mul_lt_mul_of_pos_right hcancel hp_pr.pos; nlinarith
  have hex_seed : ∃ ab ∈ seeds, (monoEdges ab).card ≤ t := by
    by_contra hall; push Not at hall
    have hge : (t + 1) * seeds.card ≤ ∑ ab ∈ seeds, (monoEdges ab).card :=
      (by simp [mul_comm] : (t + 1) * seeds.card = ∑ _ab ∈ seeds, (t + 1)).trans_le
        (Finset.sum_le_sum fun ab hab ↦ hall ab hab)
    omega
  obtain ⟨ab, hab_mem, hmono_le⟩ := hex_seed
  let L := (monoEdges ab).toList
  have hLlen : L.length ≤ t := by simpa [L] using hmono_le
  let overrides : Fin t → Option (Fin n') := fun j ↦
    if hj : j.val < L.length then some (Quot.out (L[j.val]'hj)).1 else none
  refine ⟨kernelAffineRecolor n' k hk ab.1 ab.2 overrides, ?_, ?_⟩
  · simp only [computeKernelUniversalColoringFamily, hk, ↓reduceDIte]
    exact Finset.mem_image.mpr
      ⟨(ab, overrides), Finset.mem_product.mpr ⟨hab_mem, Finset.mem_univ _⟩, rfl⟩
  · intro u v huv
    have hne : u ≠ v := G.ne_of_adj huv
    unfold kernelAffineRecolor; dsimp only
    split_ifs with hu hv hv'
    · intro heq
      have hmin_eq : (Finset.univ.filter fun j ↦ overrides j = some u).min' hu =
          (Finset.univ.filter fun j ↦ overrides j = some v).min' hv :=
        Fin.ext (Nat.add_left_cancel (Fin.mk.inj heq))
      have h1 := (Finset.mem_filter.mp (Finset.min'_mem _ hu)).2
      have h2 := (Finset.mem_filter.mp (Finset.min'_mem _ hv)).2
      rw [← hmin_eq, h1, Option.some.injEq] at h2; exact hne h2
    · intro heq
      have hval := Fin.mk.inj heq
      have := Nat.mod_lt ((ab.1 * v.val + ab.2) % nextPrimeAbove n') (show 0 < ceilSqrt k by omega)
      omega
    · intro heq
      have hval := Fin.mk.inj heq
      have := Nat.mod_lt ((ab.1 * u.val + ab.2) % nextPrimeAbove n') (show 0 < ceilSqrt k by omega)
      omega
    · intro heq
      have hcol_eq : baseCol ab u = baseCol ab v := Fin.mk.inj heq
      have hmem : s(u, v) ∈ monoEdges ab :=
        Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv, hcol_eq⟩
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hmem)
      have hidx' : idx < L.length := hidx
      let j₀ : Fin (k / ceilSqrt k) := ⟨idx, lt_of_lt_of_le hidx' hLlen⟩
      have hq : s((Quot.out (L[idx]'hidx')).1, (Quot.out (L[idx]'hidx')).2) = s(u, v) := by
        rw [← hidx_eq]; exact Quot.out_eq (L[idx]'hidx')
      rcases Sym2.eq_iff.mp hq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hu ⟨j₀, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp only [overrides, j₀, hidx', ↓reduceDIte, h1]⟩⟩
      · exact hv' ⟨j₀, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp only [overrides, j₀, hidx', ↓reduceDIte, h1]⟩⟩

/-- Subexponential size bound `2^(40 √k log(k + 2))` for `computeKernelUniversalColoringFamily`
on quadratic kernels `n' ≤ 30 k^2 + 40 k + 7`. -/
theorem computeKernelUniversalColoringFamily_kernel_card_bound {n' k : ℕ} (hn' : 1 ≤ n')
    (hk : 1 ≤ k) (hker : n' ≤ 30 * k ^ 2 + 40 * k + 7) :
    ((computeKernelUniversalColoringFamily n' k).card : ℝ) ≤
      (2 : ℝ) ^ (40 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) := by
  have hcard := computeKernelUniversalColoringFamily_card_le (k := k) hn'
  have hn'1 : n' + 1 ≤ (k + 2) ^ 6 := by
    have h2 : 81 ≤ (k + 2) ^ 4 :=
      (by norm_num : 81 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left (by omega) 4)
    calc n' + 1 ≤ 81 * k ^ 2 := by nlinarith
      _ ≤ (k + 2) ^ 4 * (k + 2) ^ 2 := Nat.mul_le_mul h2 (Nat.pow_le_pow_left (by omega) 2)
      _ = (k + 2) ^ 6 := by ring
  have h4n' : 4 * n' ^ 2 ≤ (k + 2) ^ 14 :=
    calc 4 * n' ^ 2 ≤ (k + 2) ^ 2 * ((k + 2) ^ 6) ^ 2 :=
            Nat.mul_le_mul (by nlinarith)
              ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_left hn'1 2))
      _ = (k + 2) ^ 14 := by ring
  have ht_le : ((k / ceilSqrt k : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcs_ge : Real.sqrt (k : ℝ) ≤ (ceilSqrt k : ℝ) := by rw [ceilSqrt_eq]; exact Nat.le_ceil _
    calc ((k / ceilSqrt k : ℕ) : ℝ) ≤ (k : ℝ) / (ceilSqrt k : ℝ) := Nat.cast_div_le
      _ ≤ (k : ℝ) / Real.sqrt (k : ℝ) :=
          div_le_div_of_nonneg_left hk_pos.le (Real.sqrt_pos.mpr hk_pos) hcs_ge
      _ = (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) / Real.sqrt (k : ℝ) := by
          rw [Real.mul_self_sqrt hk_pos.le]
      _ = Real.sqrt (k : ℝ) := mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hk_pos).ne'
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; simpa using hk_ge1
  have hprod_nonneg : 0 ≤ Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hk2_ge1)
  calc ((computeKernelUniversalColoringFamily n' k).card : ℝ)
      ≤ ((4 * n' ^ 2 * (n' + 1) ^ (k / ceilSqrt k) : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ ≤ ((k + 2 : ℝ) ^ 14) * ((k + 2 : ℝ) ^ 6) ^ (k / ceilSqrt k) := by
        push_cast
        exact mul_le_mul (by exact_mod_cast h4n')
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn'1) _)
          (by positivity) (by positivity)
    _ = ((k : ℝ) + 2) ^ ((14 : ℝ) + 6 * ((k / ceilSqrt k : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hk2_pos.le, ← Real.rpow_add hk2_pos]; push_cast; ring_nf
    _ ≤ ((k : ℝ) + 2) ^ (20 * Real.sqrt (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hk2_ge1 (by linarith)
    _ = Real.exp (20 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) := by
        rw [Real.rpow_def_of_pos hk2_pos, mul_comm]
    _ ≤ Real.exp (40 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2) * Real.log 2) :=
        Real.exp_le_exp.mpr (by nlinarith [half_le_log_two])
    _ = (2 : ℝ) ^ (40 * Real.sqrt (k : ℝ) * Real.log ((k : ℝ) + 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

end UniversalColoringFamilies

end Papers.arxiv_2503_07208
