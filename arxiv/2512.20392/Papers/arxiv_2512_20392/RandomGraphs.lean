module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Kühn, Lisa Sauermann, Raphael
   Steiner, Yuval Wigderson, "Disproof of the Odd Hadwiger Conjecture", arXiv:2512.20392,
   https://arxiv.org/abs/2512.20392. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20392.ProbSpace
public import Mathlib.Combinatorics.SimpleGraph.Matching

import PaperLib.Probability.Concentration.SelfBounding
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import TauCeti.Probability.Independence.DisjointBlocks
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Random Graph Sparsification and Survival Lemmas for `arxiv-2512.20392`

Formalizes Section 6.1–6.2 (`lem:first-two-sparsifications`, `lemma: one connection survives`)
of Kühn–Sauermann–Steiner–Wigderson (*Disproof of the Odd Hadwiger Conjecture*,
`arXiv:2512.20392`) under standard Lean axioms. Main declarations: `matchingNumOn`,
`measureReal_compl_exists_matching_le`, `exists_matching_le_measureReal`,
`exists_greedy_indep_subset`, and `measureReal_one_connection_survives_{prod,red,blue}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset unitInterval

namespace Papers.arxiv_2512_20392

/-! ### 1. Matching Number on Induced Subgraphs and `lem:first-two-sparsifications` -/

section FirstTwoSparsifications

/-- Maximum number of edges in a matching of `Γ` supported on `{u | b u = true}`. -/
noncomputable def matchingNumOn {U : Type*} (Γ : SimpleGraph U) (b : U → Bool) : ℕ :=
  sSup {k : ℕ | ∃ M : Γ.Subgraph, M.IsMatching ∧ M.verts ⊆ {u | b u = true} ∧
    M.edgeSet.ncard = k}

lemma matchingNumOn_def {U : Type*} (Γ : SimpleGraph U) (b : U → Bool) :
    matchingNumOn Γ b = sSup {k : ℕ | ∃ M : Γ.Subgraph, M.IsMatching ∧
      M.verts ⊆ {u | b u = true} ∧ M.edgeSet.ncard = k} := by rfl

lemma le_matchingNumOn {U : Type*} [Finite U] {Γ : SimpleGraph U} {b : U → Bool}
    {M : Γ.Subgraph} (hM : M.IsMatching) (hverts : M.verts ⊆ {u | b u = true}) :
    M.edgeSet.ncard ≤ matchingNumOn Γ b :=
  le_csSup ⟨(⊤ : Γ.Subgraph).edgeSet.ncard, fun _ ⟨_, _, _, h⟩ ↦
    h ▸ Set.ncard_le_ncard (Subgraph.edgeSet_mono le_top) (Set.toFinite _)⟩ ⟨M, hM, hverts, rfl⟩

lemma exists_matching_ncard_eq_matchingNumOn {U : Type*} [Finite U]
    (Γ : SimpleGraph U) (b : U → Bool) :
    ∃ M : Γ.Subgraph, M.IsMatching ∧ M.verts ⊆ {u | b u = true} ∧
      M.edgeSet.ncard = matchingNumOn Γ b := by
  rw [matchingNumOn_def]
  exact Nat.sSup_mem (s := {k : ℕ | ∃ M : Γ.Subgraph, M.IsMatching ∧
      M.verts ⊆ {u | b u = true} ∧ M.edgeSet.ncard = k})
    ⟨0, ⊥, fun _ h ↦ False.elim h, Set.empty_subset _, by simp⟩
    ⟨(⊤ : Γ.Subgraph).edgeSet.ncard, fun _ ⟨_, _, _, h⟩ ↦
      h ▸ Set.ncard_le_ncard (Subgraph.edgeSet_mono le_top) (Set.toFinite _)⟩

private lemma matchingNumOn_le_add_one {U : Type*} [Finite U] (Γ : SimpleGraph U)
    {i : U} {b b' : U → Bool} (hbb' : ∀ j, j ≠ i → b j = b' j) :
    matchingNumOn Γ b ≤ matchingNumOn Γ b' + 1 := by
  obtain ⟨M, hM, hverts, hcard⟩ := exists_matching_ncard_eq_matchingNumOn Γ b
  let M' : Γ.Subgraph := M.deleteVerts ({i} ∪ M.neighborSet i)
  have hM' : M'.IsMatching := fun u hu ↦ by
    rw [Subgraph.deleteVerts_verts] at hu; obtain ⟨w, hwu, hw_uniq⟩ := hM hu.1
    refine ⟨w, Subgraph.deleteVerts_adj.mpr ⟨hu.1, hu.2, M.edge_vert hwu.symm, ?_, hwu⟩,
      fun w' hw' ↦ hw_uniq w' (Subgraph.deleteVerts_le.2 hw')⟩
    rintro (rfl | ha); exacts [hu.2 (Or.inr hwu.symm), hu.2 (Or.inl (hM.eq_of_adj_right hwu ha))]
  have hverts' : M'.verts ⊆ {u | b' u = true} := fun u hu ↦ by
    rw [Subgraph.deleteVerts_verts] at hu
    exact (hbb' u fun h ↦ hu.2 (Or.inl h)).symm.trans (hverts hu.1)
  have hdiff_sub : (M.edgeSet \ M'.edgeSet).Subsingleton := by
    have hnot {x y : U} (hxy : M.Adj x y) (hx : x ≠ i) (hy : y ≠ i) :
        x ∉ ({i} ∪ M.neighborSet i : Set U) := by
      rintro (rfl | ha); exacts [hx rfl, hy (hM.eq_of_adj_right hxy.symm ha)]
    have him {e} (he : e ∈ M.edgeSet \ M'.edgeSet) : i ∈ e := by
      induction e using Sym2.ind with | _ u v =>
      have heM := Subgraph.mem_edgeSet.mp he.1; by_contra hni
      simp only [Sym2.mem_iff, not_or] at hni
      exact he.2 (Subgraph.deleteVerts_adj.mpr ⟨M.edge_vert heM, hnot heM (Ne.symm hni.1)
        (Ne.symm hni.2), M.edge_vert heM.symm,
        hnot heM.symm (Ne.symm hni.2) (Ne.symm hni.1), heM⟩)
    intro e₁ he₁ e₂ he₂
    obtain ⟨v₁, rfl⟩ := Sym2.mem_iff_exists.mp (him he₁)
    obtain ⟨v₂, rfl⟩ := Sym2.mem_iff_exists.mp (him he₂)
    exact congrArg (s(i, ·)) (hM.eq_of_adj_left he₁.1 he₂.1)
  have := Set.ncard_sdiff_add_ncard_of_subset
    (Subgraph.edgeSet_mono (H₁ := M') Subgraph.deleteVerts_le) (Set.toFinite _)
  have := (Set.ncard_le_one (Set.toFinite _)).mpr hdiff_sub
  have := le_matchingNumOn hM' hverts'; omega

private lemma isLowerCertifiable_matchingNumOn {U : Type*} [Finite U] (Γ : SimpleGraph U) :
    IsLowerCertifiable (fun b : U → Bool ↦ (matchingNumOn Γ b : ℝ)) 2 := by
  classical
  rw [isLowerCertifiable_iff]; intro b
  obtain ⟨M, hM, hverts, hcard⟩ := exists_matching_ncard_eq_matchingNumOn Γ b
  have hfin : M.verts.Finite := Set.toFinite _
  have := Fintype.ofFinite M.verts; have := Fintype.ofFinite M.coe.edgeSet
  have hvc : M.verts.ncard = 2 * M.edgeSet.ncard := by
    have hsum : (∑ v : M.verts, M.coe.degree v) = M.verts.ncard := by
      simp [fun v : M.verts ↦ (M.coe_degree v).trans
        (M.degree_eq_one_iff_existsUnique_adj.mpr (hM v.2)), Set.fintypeCard_eq_ncard]
    rw [← hsum, ← M.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ← Set.fintypeCard_eq_ncard, ← SimpleGraph.edgeFinset_card]
    convert M.coe.sum_degrees_eq_twice_card_edges
  refine ⟨hfin.toFinset, by rw [← Set.ncard_eq_toFinset_card _ hfin, hvc, hcard]; norm_cast, ?_⟩
  intro b' hb'; rw [← hcard]; exact_mod_cast le_matchingNumOn hM fun u hu ↦
    (hb' u ((Set.Finite.mem_toFinset hfin).mpr hu)).trans (hverts hu)

private noncomputable def isIsolatedEdge {U : Type*} (Γ : SimpleGraph U)
    (e : Sym2 U) (b : U → Bool) : Prop :=
  e ∈ Γ.edgeSet ∧ (∀ u ∈ e, b u = true) ∧ (∀ u ∈ e, ∀ w : U, Γ.Adj u w → w ∉ e → b w = false)

private lemma isolatedEdge_ncard_le_matchingNumOn {U : Type*} [Finite U]
    (Γ : SimpleGraph U) (b : U → Bool) :
    {e : Sym2 U | isIsolatedEdge Γ e b}.ncard ≤ matchingNumOn Γ b := by
  let M : Γ.Subgraph :=
    { verts := {u : U | ∃ e ∈ {e | isIsolatedEdge Γ e b}, u ∈ e}
      Adj := fun u v ↦ s(u, v) ∈ {e | isIsolatedEdge Γ e b}
      adj_sub := fun h ↦ (Γ.mem_edgeSet).mp h.1
      edge_vert := fun h ↦ ⟨_, h, Sym2.mem_mk_left _ _⟩
      symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩ }
  have hM : M.IsMatching := fun u ⟨e, he, hue⟩ ↦ by
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hue
    refine ⟨v, he, fun w hwu ↦ by_contra fun hwv ↦ ?_⟩
    have hadj : Γ.Adj u w := (Γ.mem_edgeSet).mp hwu.1
    exact Bool.false_ne_true ((he.2.2 u (Sym2.mem_mk_left u v) w hadj
      (by simp [Sym2.mem_iff, hadj.ne.symm, hwv])) ▸ hwu.2.1 w (Sym2.mem_mk_right u w))
  have hE_eq : {e : Sym2 U | isIsolatedEdge Γ e b} = M.edgeSet := by
    ext e; induction e using Sym2.ind; simp [M]
  simpa [← hE_eq] using le_matchingNumOn hM fun _ ⟨_, he, hue⟩ ↦ he.2.1 _ hue

private lemma isolatedEdge_prob_ge {U : Type*} [Fintype U]
    (Γ : SimpleGraph U) (q : unitInterval)
    (hq : let _ := Classical.decRel Γ.Adj; (Γ.maxDegree : ℝ) * (q : ℝ) ≤ 1)
    {e : Sym2 U} (he : e ∈ Γ.edgeSet) :
    (q : ℝ) ^ 2 / 10 ≤ (Measure.pi fun _ : U ↦ bernoulliMeasure true false q).real
      {b : U → Bool | isIsolatedEdge Γ e b} := by
  classical
  induction e using Sym2.ind with | _ u v =>
  have huv : Γ.Adj u v := (Γ.mem_edgeSet).mp he
  let A : Finset U := {u, v}; let B : Finset U := (Γ.neighborFinset u ∪ Γ.neighborFinset v) \ A
  have hBcard : B.card ≤ 2 * (Γ.maxDegree - 1) := by
    have hd1 {x y : U} (hxy : Γ.Adj x y) :
        ((Γ.neighborFinset x).erase y).card ≤ Γ.maxDegree - 1 := by
      rw [Finset.card_erase_of_mem ((Γ.mem_neighborFinset x y).mpr hxy),
        Γ.card_neighborFinset_eq_degree]; exact Nat.sub_le_sub_right (Γ.degree_le_maxDegree x) 1
    refine (Finset.card_le_card (t := (Γ.neighborFinset u).erase v ∪
      (Γ.neighborFinset v).erase u) fun w hw ↦ ?_).trans ((Finset.card_union_le _ _).trans
        (by linarith [hd1 huv, hd1 huv.symm]))
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hw
    simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    rcases Finset.mem_union.mp h1 with h | h
    exacts [Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h2.2, h⟩),
      Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2.1, h⟩)]
  let S : U → Set Bool := fun x ↦ if x ∈ A then {true} else if x ∈ B then {false} else Set.univ
  have hset : {b : U → Bool | isIsolatedEdge Γ s(u, v) b} = (Set.univ : Set U).pi S := by
    ext b; simp only [Set.mem_ofPred_eq, isIsolatedEdge, he, true_and, Set.mem_pi, Set.mem_univ,
      forall_true_left, S]
    refine ⟨fun ⟨h1, h2⟩ x ↦ ?_, fun h ↦ ⟨fun x hx ↦ ?_, fun x hx w hxw hwn ↦ ?_⟩⟩
    · split_ifs with hxA hxB
      · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
        rcases hxA with rfl | rfl <;> exact h1 _ (by simp)
      · simp only [B, Finset.mem_sdiff, Finset.mem_union, Γ.mem_neighborFinset, A,
          Finset.mem_insert, Finset.mem_singleton, not_or] at hxB
        rcases hxB.1 with hux | hvx
        exacts [h2 u (Sym2.mem_mk_left u v) x hux (by simp [hxB.2]),
          h2 v (Sym2.mem_mk_right u v) x hvx (by simp [hxB.2])]
      · trivial
    · simpa [show x ∈ A by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [A]] using h x
    · have hwA : w ∉ A := by simpa [A, Sym2.mem_iff] using hwn
      have hwB : w ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr
        (by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [Γ.mem_neighborFinset, hxw]), hwA⟩
      simpa [hwA, hwB] using h w
  have hprod_term (x : U) : (bernoulliMeasure true false q (S x)).toReal =
      (if x ∈ A then (q : ℝ) else 1) * (if x ∈ B then 1 - (q : ℝ) else 1) := by
    dsimp only [S]; split_ifs with hxA hxB
    · exact absurd hxB (Finset.disjoint_left.mp Finset.disjoint_sdiff hxA)
    · rw [bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)]
      simp
    · rw [bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl]
      simp
    · simp
  have hreal : (Measure.pi fun _ : U ↦ bernoulliMeasure true false q).real
      {b : U → Bool | isIsolatedEdge Γ s(u, v) b} = (q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ B.card := by
    rw [measureReal_def, hset, Measure.pi_pi, ENNReal.toReal_prod]
    simp_rw [hprod_term, Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, Finset.prod_const]
    rw [show A.card = 2 from Finset.card_pair huv.ne]
  rw [hreal]
  have hd_pos : 1 ≤ Γ.maxDegree :=
    Nat.succ_le_of_lt (huv.degree_pos_left.trans_le (Γ.degree_le_maxDegree u))
  have hd_r : (0 : ℝ) < Γ.maxDegree := by exact_mod_cast hd_pos
  have hqd : (q : ℝ) ≤ 1 / (Γ.maxDegree : ℝ) := by
    rw [le_div_iff₀ hd_r, mul_comm]; convert hq using 2
  have hexp1 : Real.exp (-1) ≤ (1 - 1 / (Γ.maxDegree : ℝ)) ^ (Γ.maxDegree - 1) := by
    rcases eq_or_lt_of_le hd_pos with h1 | hd2; · rw [← h1]; simp
    have hd1 : (0 : ℝ) < (Γ.maxDegree : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hd2)
    have hpow : (1 + 1 / ((Γ.maxDegree : ℝ) - 1)) ^ (Γ.maxDegree - 1) ≤ Real.exp 1 :=
      (pow_le_pow_left₀ (by positivity) ((add_comm 1 _).trans_le (Real.add_one_le_exp _))
        _).trans_eq (by rw [← Real.exp_nat_mul, Nat.cast_sub hd_pos, Nat.cast_one,
          mul_one_div_cancel hd1.ne'])
    rw [show 1 - 1 / (Γ.maxDegree : ℝ) = (1 + 1 / ((Γ.maxDegree : ℝ) - 1))⁻¹ by
      field_simp [hd_r.ne', hd1.ne']; ring, inv_pow, Real.exp_neg]
    exact inv_anti₀ (pow_pos (by positivity) _) hpow
  have h10 : (1 / 10 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have hsq : Real.exp (-2) ≤ (1 - (q : ℝ)) ^ (2 * (Γ.maxDegree - 1)) := by
    rw [mul_comm 2, pow_mul]
    exact (le_of_eq (by rw [← Real.exp_nat_mul]; norm_num)).trans (pow_le_pow_left₀
      (Real.exp_pos (-1)).le (hexp1.trans (pow_le_pow_left₀ (sub_nonneg.mpr
        (div_le_one_of_le₀ (by exact_mod_cast hd_pos) hd_r.le)) (sub_le_sub_left hqd 1) _)) 2)
  exact (mul_le_mul_of_nonneg_left (h10.trans (hsq.trans (pow_le_pow_of_le_one
    (sub_nonneg.mpr (unitInterval.le_one q)) (sub_le_self _ (unitInterval.nonneg q)) hBcard)))
      (sq_nonneg (q : ℝ))).trans_eq' (by ring)

/-- **Lemma `lem:first-two-sparsifications`**: if `Γ` has `Δ(Γ) * q ≤ 1` and `b : U → Bool`
selects vertices independently with probability `q`, then with probability at least
`1 - exp (- q^2 * e(Γ) / 200)` there is a matching of `Γ` in `{u | b u = true}` of size
at least `q^2 * e(Γ) / 20`. -/
theorem measureReal_compl_exists_matching_le {U : Type*} [Fintype U]
    (Γ : SimpleGraph U) (q : unitInterval)
    (hq : let _ := Classical.decRel Γ.Adj; (Γ.maxDegree : ℝ) * (q : ℝ) ≤ 1) :
    (Measure.pi fun _ : U ↦ bernoulliMeasure true false q).real
        {b : U → Bool | ∃ M : Γ.Subgraph, M.IsMatching ∧ M.verts ⊆ {u | b u = true} ∧
          (q : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) / 20 ≤ (M.edgeSet.ncard : ℝ)}ᶜ ≤
      Real.exp (-((q : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) / 200)) := by
  classical
  let μ : Measure (U → Bool) := Measure.pi fun _ : U ↦ bernoulliMeasure true false q
  by_cases hE0 : (q : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) = 0
  · rw [show {b : U → Bool | ∃ M : Γ.Subgraph, M.IsMatching ∧ M.verts ⊆ {u | b u = true} ∧
        (q : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) / 20 ≤ (M.edgeSet.ncard : ℝ)} = Set.univ from
      Set.eq_univ_iff_forall.mpr fun _ ↦ ⟨⊥, fun _ h ↦ False.elim h, Set.empty_subset _,
        by simp [hE0]⟩, Set.compl_univ, measureReal_empty]; exact Real.exp_nonneg _
  have hE_pos : 0 < (q : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) :=
    lt_of_le_of_ne (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Ne.symm hE0)
  let f : (U → Bool) → ℝ := fun b ↦ (matchingNumOn Γ b : ℝ)
  have hf_exp : (q : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) / 10 ≤ ∫ b, f b ∂μ := by
    let E_fin : Finset (Sym2 U) := Γ.edgeSet.toFinite.toFinset
    let ind : Sym2 U → (U → Bool) → ℝ := fun e ↦ {b | isIsolatedEdge Γ e b}.indicator 1
    have hpt : ∀ b : U → Bool, ∑ e ∈ E_fin, ind e b ≤ f b := fun b ↦ by
      have hle : (E_fin.filter fun e ↦ isIsolatedEdge Γ e b).card ≤
          {e : Sym2 U | isIsolatedEdge Γ e b}.ncard :=
        (Set.ncard_coe_finset _).symm.trans_le (Set.ncard_le_ncard
          (fun e he ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2) (Set.toFinite _))
      simp only [ind, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, Finset.sum_boole, f]
      exact Nat.cast_le (α := ℝ).mpr (hle.trans (isolatedEdge_ncard_le_matchingNumOn Γ b))
    calc (q : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) / 10 = ∑ _e ∈ E_fin, ((q : ℝ) ^ 2 / 10) := by
            rw [Finset.sum_const, nsmul_eq_mul,
              ← Set.ncard_eq_toFinset_card Γ.edgeSet (Set.toFinite _)]; ring
      _ ≤ ∑ e ∈ E_fin, ∫ b, ind e b ∂μ := Finset.sum_le_sum fun e he ↦ by
            rw [integral_indicator_one (Set.toFinite _).measurableSet]
            exact isolatedEdge_prob_ge Γ q hq ((Set.Finite.mem_toFinset _).mp he)
      _ = ∫ b, (∑ e ∈ E_fin, ind e b) ∂μ :=
            (integral_finsetSum (μ := μ) E_fin fun _ _ ↦ Integrable.of_finite).symm
      _ ≤ ∫ b, f b ∂μ := integral_mono (integrable_finsetSum (μ := μ) _ fun _ _ ↦
            Integrable.of_finite) Integrable.of_finite hpt
  have hbd : HasBoundedDifferences f (fun _ ↦ 1) := by
    rw [hasBoundedDifferences_iff]; intro i b b' hbb'; dsimp only [f]
    have h1 : (matchingNumOn Γ b : ℝ) ≤ matchingNumOn Γ b' + 1 := by
      exact_mod_cast matchingNumOn_le_add_one Γ hbb'
    have h2 : (matchingNumOn Γ b' : ℝ) ≤ matchingNumOn Γ b + 1 := by
      exact_mod_cast matchingNumOn_le_add_one Γ fun j hj ↦ (hbb' j hj).symm
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  let m : ℝ := ∫ b, f b ∂μ; have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hf_exp
  have hconc := (isLowerCertifiable_matchingNumOn Γ).measureReal_lt_integral_sub_le_of_countable
    (fun _ : U ↦ bernoulliMeasure true false q) Measurable.of_discrete
    (fun _ ↦ Nat.cast_nonneg _) hbd (by norm_num : (0 : ℝ) ≤ 2) (t := m / 2) (by linarith)
  have hsub : {b : U → Bool | ∃ M : Γ.Subgraph, M.IsMatching ∧ M.verts ⊆ {u | b u = true} ∧
      (q : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) / 20 ≤ (M.edgeSet.ncard : ℝ)}ᶜ ⊆
      {b : U → Bool | f b < m - m / 2} := fun b hb ↦ by
    obtain ⟨M, hM, hverts, hcard⟩ := exists_matching_ncard_eq_matchingNumOn Γ b
    have hlt : f b < (q : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) / 20 :=
      not_le.mp fun hge ↦ hb ⟨M, hM, hverts, by simpa [f, hcard] using hge⟩
    change f b < m - m / 2; linarith
  exact (measureReal_mono hsub).trans (hconc.trans (Real.exp_le_exp.mpr (by
    rw [show (m / 2) ^ 2 / (2 * (2 * m + m / 2 / 3)) = (3 / 52 : ℝ) * m by
      field_simp [hm_pos.ne']; ring]; linarith)))

/-- Complement lower-bound form of `measureReal_compl_exists_matching_le`. -/
theorem exists_matching_le_measureReal {U : Type*} [Fintype U]
    (Γ : SimpleGraph U) (q : unitInterval)
    (hq : let _ := Classical.decRel Γ.Adj; (Γ.maxDegree : ℝ) * (q : ℝ) ≤ 1) :
    1 - Real.exp (-((q : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) / 200)) ≤
      (Measure.pi fun _ : U ↦ bernoulliMeasure true false q).real
        {b : U → Bool | ∃ M : Γ.Subgraph, M.IsMatching ∧ M.verts ⊆ {u | b u = true} ∧
          (q : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) / 20 ≤ (M.edgeSet.ncard : ℝ)} := by
  let S := {b : U → Bool | ∃ M : Γ.Subgraph, M.IsMatching ∧ M.verts ⊆ {u | b u = true} ∧
    (q : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) / 20 ≤ (M.edgeSet.ncard : ℝ)}
  linarith [probReal_compl_eq_one_sub (μ := Measure.pi fun _ : U ↦ bernoulliMeasure true false q)
    (Set.toFinite S).measurableSet, measureReal_compl_exists_matching_le Γ q hq]

end FirstTwoSparsifications

/-! ### 2. Greedy Conflict-Free Submatching and Edge-Pair Survival -/

section OneConnectionSurvives

/-- Greedy independent subset selection in a finite set with symmetric bounded conflict degree:
if every `a ∈ A` conflicts with at most `D` other elements of `A`, then there exists `J ⊆ A`
with `A.card ≤ J.card * (D + 1)` and no conflicts between distinct elements of `J`. -/
lemma exists_greedy_indep_subset {α : Type*} [DecidableEq α] (A : Finset α)
    (conflict : α → α → Prop) [DecidableRel conflict] (hsymm : Std.Symm conflict) (D : ℕ)
    (hdeg : ∀ a ∈ A, (A.filter fun b ↦ b ≠ a ∧ conflict a b).card ≤ D) :
    ∃ J ⊆ A, A.card ≤ J.card * (D + 1) ∧ ∀ a ∈ J, ∀ b ∈ J, a ≠ b → ¬ conflict a b := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ k IH =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp [← hn], fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    let N := insert a₀ (A.filter fun b ↦ b ≠ a₀ ∧ conflict a₀ b); let A' := A \ N
    have hA'_lt : A'.card < A.card := Finset.card_lt_card ⟨Finset.sdiff_subset,
      fun h ↦ (Finset.mem_sdiff.mp (h ha₀)).2 (Finset.mem_insert_self _ _)⟩
    obtain ⟨J', hJ's, hJ'c, hJ'i⟩ := IH A'.card (hn ▸ hA'_lt) A' (fun a ha ↦
      (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
        (hdeg a (Finset.sdiff_subset ha))) rfl
    refine ⟨insert a₀ J', Finset.insert_subset_iff.mpr ⟨ha₀, hJ's.trans Finset.sdiff_subset⟩,
      ?_, fun x hx y hy hxy ↦ ?_⟩
    · have hN : N.card ≤ D + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hdeg a₀ ha₀) 1)
      have hsp : A'.card + (A ∩ N).card = A.card := Finset.card_sdiff_add_card_inter A N
      have hin := Finset.card_le_card (Finset.inter_subset_right : A ∩ N ⊆ N)
      rw [Finset.card_insert_of_notMem fun h ↦ (Finset.mem_sdiff.mp (hJ's h)).2
        (Finset.mem_insert_self _ _), Nat.succ_mul]; omega
    · rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact fun hc ↦ (Finset.mem_sdiff.mp (hJ's hy')).2 (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.sdiff_subset (hJ's hy'), hxy.symm, hc⟩))
      · exact fun hc ↦ (Finset.mem_sdiff.mp (hJ's hx')).2 (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.sdiff_subset (hJ's hx'), hxy, hsymm.symm _ _ hc⟩))
      · exact hJ'i x hx' y hy' hxy

private lemma iIndepFun_disjointBlocks {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    {Z : ∀ i, Ω → α i} (hZ : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    {B : κ → Finset ι} (hB : Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂))
    {f : ∀ k, Ω → β k} (hf : ∀ k, Measurable[TauCeti.Probability.blockSigma Z (B k)] (f k)) :
    iIndepFun f μ := by
  classical
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k T hkT IH =>
    let hsetsT := fun j (hj : j ∈ T) ↦ hsets j (Finset.mem_insert_of_mem hj)
    have hdisjS : Disjoint (B k : Set ι) (⋃ j ∈ (T : Set κ), (B j : Set ι)) :=
      Set.disjoint_iUnion₂_right.mpr fun j hj ↦
        Finset.disjoint_coe.mpr (hB fun h ↦ hkT (h ▸ hj))
    have hm₂ : MeasurableSet[TauCeti.Probability.blockSigma Z
        (⋃ j ∈ (T : Set κ), (B j : Set ι))] (⋂ j ∈ T, f j ⁻¹' sets j) :=
      let _ := TauCeti.Probability.blockSigma Z (⋃ j ∈ (T : Set κ), (B j : Set ι))
      Finset.measurableSet_biInter T fun j hj ↦ TauCeti.Probability.blockSigma_mono
        (Set.subset_biUnion_of_mem (u := fun i ↦ (B i : Set ι)) hj) _ (hf j (hsetsT j hj))
    rw [Finset.set_biInter_insert, Finset.prod_insert hkT,
      ((TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas
        hdisjS).indepSet_of_measurableSet (hf k (hsets k (Finset.mem_insert_self k T)))
        hm₂).measure_inter_eq_mul, IH hsetsT]

private def triNbrBound (m : ℕ) (K : SimpleGraph (Fin m)) : Prop :=
  let _ := Classical.decRel K.Adj
  ∀ u v : Fin m, K.Adj u v →
    ((Finset.univ.filter fun w : Fin m ↦ K.Adj u w ∧ K.Adj v w).card : ℝ) ≤ 20 * Real.log (m : ℝ)

private def noPairSurvives {m : ℕ}
    (Γ : SimpleGraph {e : Sym2 (Fin m) // ¬ e.IsDiag}) (K T : SimpleGraph (Fin m)) : Prop :=
  ¬ ∃ e f, Γ.Adj e f ∧ e.1 ∈ (deleteTriangleEdges (K ⊓ T)).edgeSet ∧
    f.1 ∈ (deleteTriangleEdges (K ⊓ T)).edgeSet

private def triPred {m : ℕ} (Kstar : SimpleGraph (Fin m))
    (e g : {g : Sym2 (Fin m) // ¬ g.IsDiag}) : Prop :=
  g = e ∨ ∃ u v w : Fin m, Kstar.Adj u v ∧ Kstar.Adj u w ∧ Kstar.Adj v w ∧
    e.1 = s(u, v) ∧ (g.1 = s(u, w) ∨ g.1 = s(v, w))

private noncomputable def triSet {m : ℕ} (Kstar : SimpleGraph (Fin m))
    (e : {g : Sym2 (Fin m) // ¬ g.IsDiag}) : Finset {g : Sym2 (Fin m) // ¬ g.IsDiag} :=
  let _ := Classical.decPred (triPred Kstar e); Finset.univ.filter (triPred Kstar e)

private lemma mem_triSet {m : ℕ} {Kstar : SimpleGraph (Fin m)}
    {e g : {g : Sym2 (Fin m) // ¬ g.IsDiag}} : g ∈ triSet Kstar e ↔ triPred Kstar e g := by
  classical
  rw [triSet, Finset.filter_congr_decidable, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

private lemma triSet_symm {m : ℕ} {Kstar : SimpleGraph (Fin m)}
    {e g : {g : Sym2 (Fin m) // ¬ g.IsDiag}} (h : g ∈ triSet Kstar e) : e ∈ triSet Kstar g := by
  rw [mem_triSet] at h ⊢; rcases h with rfl | ⟨u, v, w, huv, huw, hvw, he, hg | hg⟩
  exacts [Or.inl rfl, Or.inr ⟨u, w, v, huw, huv, hvw.symm, hg, Or.inl he⟩,
    Or.inr ⟨v, w, u, hvw, huv.symm, huw.symm, hg, Or.inl (he.trans Sym2.eq_swap)⟩]

private lemma triSet_card_le {m : ℕ} (hm : 1 ≤ m) (Kstar : SimpleGraph (Fin m))
    (hT : triNbrBound m Kstar) (e : {g : Sym2 (Fin m) // ¬ g.IsDiag}) :
    ((triSet Kstar e).card : ℝ) ≤ 40 * Real.log (m : ℝ) + 1 := by
  classical
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  by_cases he : e.1 ∈ Kstar.edgeSet
  · rcases e with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    let W := Finset.univ.filter fun w ↦ Kstar.Adj u₀ w ∧ Kstar.Adj v₀ w
    have hW_card : (W.card : ℝ) ≤ 20 * Real.log (m : ℝ) := by
      convert hT u₀ v₀ ((Kstar.mem_edgeSet).mp he)
    let img (w : Fin m) : Finset {g : Sym2 (Fin m) // ¬ g.IsDiag} :=
      (Finset.univ.filter fun g ↦ g.1 = s(u₀, w)) ∪ (Finset.univ.filter fun g ↦ g.1 = s(v₀, w))
    have hc (x : Sym2 (Fin m)) :
        (Finset.univ.filter fun g : {g : Sym2 (Fin m) // ¬ g.IsDiag} ↦ g.1 = x).card ≤ 1 :=
      Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦
        Subtype.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
    have hcov : triSet Kstar ⟨s(u₀, v₀), he₀⟩ ⊆ insert ⟨s(u₀, v₀), he₀⟩ (W.biUnion img) := by
      intro g hg; rcases mem_triSet.mp hg with rfl | ⟨u, v, w, _, huw, hvw, huv_eq, hg_eq⟩
      · exact Finset.mem_insert_self _ _
      · rw [Sym2.eq_iff] at huv_eq; refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩, by
          rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hg_eq with h | h <;> simp [img, h]⟩)
    have hle : ((triSet Kstar ⟨s(u₀, v₀), he₀⟩).card : ℝ) ≤ 2 * (W.card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hcov).trans ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ ↦
          (Finset.card_union_le _ _).trans (add_le_add (hc s(u₀, w)) (hc s(v₀, w))))).trans_eq
          (by simp [Finset.sum_const, smul_eq_mul, mul_comm])) 1))
    linarith
  · have hle1 : ((triSet Kstar e).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card (t := {e}) fun g hg ↦ (mem_triSet.mp hg).elim
        (fun h ↦ h ▸ Finset.mem_singleton_self _) fun ⟨_, _, _, huv, _, _, he_eq, _⟩ ↦
        absurd (he_eq ▸ (Kstar.mem_edgeSet).mpr huv) he).trans_eq (Finset.card_singleton e)
    linarith

private lemma fromEdgeSet_image_edgeSet {m : ℕ} (B : Set {g : Sym2 (Fin m) // ¬ g.IsDiag}) :
    (SimpleGraph.fromEdgeSet (Subtype.val '' B)).edgeSet = Subtype.val '' B := by
  ext e; induction e using Sym2.ind; simp only [mem_edgeSet, fromEdgeSet_adj, Set.mem_image]
  exact ⟨fun h ↦ h.1, fun ⟨g, hg, hv⟩ ↦ ⟨⟨g, hg, hv⟩, fun he ↦ g.2 (hv ▸ by simp [he])⟩⟩

private lemma cond_survives_le {m : ℕ} (hm : 1 ≤ m) {qThin : unitInterval}
    (Kstar : SimpleGraph (Fin m)) (Γ : SimpleGraph {e : Sym2 (Fin m) // ¬ e.IsDiag})
    (hT : triNbrBound m Kstar) {Mstar : Γ.Subgraph} (hMstar : Mstar.IsMatching)
    (hverts : Mstar.verts ⊆ {e | e.1 ∈ Kstar.edgeSet})
    (hlog_ge200 : 200 ≤ Real.log (m : ℝ)) (hqt_eq : (qThin : ℝ) = 1 / (Real.log (m : ℝ)) ^ 2)
    (hqt_pos : 0 < (qThin : ℝ)) (hqt_lt1 : (qThin : ℝ) < 1)
    {M_sz : ℝ} (hM_lb : M_sz ≤ (Mstar.edgeSet.ncard : ℝ)) :
    (G(Fin m, qThin)).real {T | noPairSurvives Γ Kstar T} ≤ Real.exp
      (-(M_sz / (5000 * (Real.log (m : ℝ)) ^ 2 + 1) / (2 * (Real.log (m : ℝ)) ^ 4))) := by
  classical
  let V := {g : Sym2 (Fin m) // ¬ g.IsDiag}
  let A : Finset (Sym2 V) := Mstar.edgeSet.toFinite.toFinset
  let S (ef : Sym2 V) : Finset V := ef.toFinset.biUnion (triSet Kstar)
  have hS_card : ∀ ef ∈ A, ((S ef).card : ℝ) ≤ 100 * Real.log (m : ℝ) := fun ef _ ↦ by
    have hs : ((S ef).card : ℝ) ≤ (ef.toFinset.card : ℝ) * (40 * Real.log (m : ℝ) + 1) := by
      calc ((S ef).card : ℝ)
          ≤ ∑ e ∈ ef.toFinset, ((triSet Kstar e).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ ef.toFinset, (40 * Real.log (m : ℝ) + 1) :=
            Finset.sum_le_sum fun e _ ↦ triSet_card_le hm Kstar hT e
        _ = (ef.toFinset.card : ℝ) * (40 * Real.log (m : ℝ) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (ef.toFinset.card : ℝ) ≤ 2 := by rw [Sym2.card_toFinset]; split_ifs <;> norm_num
    nlinarith [show 0 ≤ 40 * Real.log (m : ℝ) + 1 by linarith]
  have hA_uniq {e : V} {ef₁ ef₂ : Sym2 V} (h1 : ef₁ ∈ A) (h2 : ef₂ ∈ A)
      (he1 : e ∈ ef₁) (he2 : e ∈ ef₂) : ef₁ = ef₂ := by
    obtain ⟨v₁, rfl⟩ := Sym2.mem_iff_exists.mp he1; obtain ⟨v₂, rfl⟩ := Sym2.mem_iff_exists.mp he2
    exact congrArg (s(e, ·)) (hMstar.eq_of_adj_left (Subgraph.mem_edgeSet.mp
      ((Set.Finite.mem_toFinset _).mp h1)) (Subgraph.mem_edgeSet.mp
        ((Set.Finite.mem_toFinset _).mp h2)))
  have hg_deg (g : V) : ((A.filter fun ef ↦ g ∈ S ef).card : ℝ) ≤ 50 * Real.log (m : ℝ) := by
    have hcov : (A.filter fun ef ↦ g ∈ S ef) ⊆
        (triSet Kstar g).biUnion fun e ↦ A.filter fun ef ↦ e ∈ ef := fun ef hef ↦ by
      obtain ⟨e, h1, h2⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hef).2
      exact Finset.mem_biUnion.mpr ⟨e, triSet_symm h2,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hef).1, Sym2.mem_toFinset.mp h1⟩⟩
    have h2 : (A.filter fun ef ↦ g ∈ S ef).card ≤ (triSet Kstar g).card := by
      calc (A.filter fun ef ↦ g ∈ S ef).card
          ≤ ((triSet Kstar g).biUnion fun e ↦ A.filter fun ef ↦ e ∈ ef).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ e ∈ triSet Kstar g, (A.filter fun ef ↦ e ∈ ef).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ triSet Kstar g, 1 :=
            Finset.sum_le_sum fun e _ ↦ Finset.card_le_one.mpr fun _ h1 _ h2 ↦
              hA_uniq (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
                (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        _ = (triSet Kstar g).card := by simp
    exact (Nat.cast_le.mpr h2).trans ((triSet_card_le hm Kstar hT g).trans (by linarith))
  let conflict (ef₁ ef₂ : Sym2 V) : Prop := ¬ Disjoint (S ef₁) (S ef₂)
  let D : ℕ := Nat.floor (5000 * (Real.log (m : ℝ)) ^ 2)
  have hconf_deg :
      ∀ ef ∈ A, (A.filter fun ef' ↦ ef' ≠ ef ∧ conflict ef ef').card ≤ D := fun ef hef ↦ by
    have hcov : (A.filter fun ef' ↦ ef' ≠ ef ∧ conflict ef ef') ⊆
        (S ef).biUnion fun g ↦ A.filter fun ef' ↦ g ∈ S ef' := fun ef' hef' ↦ by
      obtain ⟨g, hg1, hg2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hef').2.2
      exact Finset.mem_biUnion.mpr ⟨g, hg1,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hef').1, hg2⟩⟩
    refine Nat.le_floor ((Nat.cast_le.mpr ((Finset.card_le_card hcov).trans
      Finset.card_biUnion_le)).trans ?_)
    push_cast; exact (Finset.sum_le_sum fun g _ ↦ hg_deg g).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]; nlinarith [hS_card ef hef])
  obtain ⟨M, hMA, hMcard, hMindep⟩ := exists_greedy_indep_subset A conflict
    ⟨fun _ _ h hd ↦ h hd.symm⟩ D hconf_deg
  have hM_disj : Pairwise fun x y : ↥M ↦ Disjoint (S x.1) (S y.1) := fun x y hxy ↦
    by_contra fun hnd ↦ hMindep x.1 x.2 y.1 y.2 (fun h ↦ hxy (Subtype.ext h)) hnd
  let Z : V → SimpleGraph (Fin m) → Bool := fun g T ↦ graphToBoolEquiv (Fin m) T g
  let good (ef : ↥M) (T : SimpleGraph (Fin m)) : Prop := ∀ g ∈ S ef.1, g.1 ∈ T.edgeSet ↔ g ∈ ef.1
  let X (ef : ↥M) (T : SimpleGraph (Fin m)) : Bool :=
    @decide (good ef T) (Classical.propDecidable _)
  have hX_block (ef : ↥M) : Measurable[TauCeti.Probability.blockSigma Z (S ef.1)] (X ef) := by
    let ψ : ((S ef.1 : Set V) → Bool) → Bool := fun v ↦
      @decide (∀ g : (S ef.1 : Set V), v g = true ↔ g.1 ∈ ef.1) (Classical.propDecidable _)
    rw [show X ef = ψ ∘ (fun T (i : (S ef.1 : Set V)) ↦ Z i.1 T) by
      ext T; apply Bool.eq_iff_iff.mpr; dsimp only [X, ψ, Function.comp_apply]
      rw [@decide_eq_true_iff _ (Classical.propDecidable _),
        @decide_eq_true_iff _ (Classical.propDecidable _)]
      simp only [good, Z, graphToBoolEquiv_apply_eq_true, Subtype.forall, Finset.mem_coe],
      TauCeti.Probability.blockSigma_eq_comap_restrict]
    exact Measurable.of_discrete.comp (measurable_iff_comap_le.mpr le_rfl)
  have hX_indep : iIndepFun X G(Fin m, qThin) := iIndepFun_disjointBlocks
    (iIndepFun_edgeIndicator_binomialRandom m qThin)
    (fun g ↦ (measurable_pi_apply g).comp (graphToBoolEquiv (Fin m)).measurable) hM_disj hX_block
  have hsurv_good : ∀ ef : ↥M, ∀ T : SimpleGraph (Fin m), good ef T →
      ¬ noPairSurvives Γ Kstar T := fun ef T hgood hno ↦ by
    have hefM : ef.1 ∈ Mstar.edgeSet := (Set.Finite.mem_toFinset _).mp (hMA ef.2)
    induction h_eq : ef.1 using Sym2.ind with | _ e₁ e₂ =>
    rw [h_eq, Subgraph.mem_edgeSet] at hefM
    have h_ef_sub : ∀ e : V, e ∈ ef.1 → e.1 ∈ (deleteTriangleEdges (Kstar ⊓ T)).edgeSet := by
      intro e he_ef
      have heT : e.1 ∈ T.edgeSet := (hgood e (Finset.mem_biUnion.mpr
        ⟨e, Sym2.mem_toFinset.mpr he_ef, mem_triSet.mpr (Or.inl rfl)⟩)).mpr he_ef
      have heK : e.1 ∈ Kstar.edgeSet := by
        rcases Sym2.mem_iff.mp (h_eq ▸ he_ef) with rfl | rfl
        exacts [hverts (Mstar.edge_vert hefM), hverts (Mstar.edge_vert hefM.symm)]
      induction he0 : e.1 using Sym2.ind with | _ u v =>
      have huvK : Kstar.Adj u v := by rw [← Kstar.mem_edgeSet, ← he0]; exact heK
      rw [mem_edgeSet, deleteTriangleEdges_adj]
      refine ⟨⟨huvK, by rw [← T.mem_edgeSet, ← he0]; exact heT⟩,
        fun ⟨w, ⟨huwK, huwT⟩, ⟨hvwK, hvwT⟩⟩ ↦ ?_⟩
      have hmem (g : V) (hgT : g.1 ∈ T.edgeSet) (hg : g.1 = s(u, w) ∨ g.1 = s(v, w)) : g ∈ ef.1 :=
        (hgood g (Finset.mem_biUnion.mpr ⟨e, Sym2.mem_toFinset.mpr he_ef,
          mem_triSet.mpr (Or.inr ⟨u, v, w, huvK, huwK, hvwK, he0, hg⟩)⟩)).mp hgT
      have hg1 := hmem ⟨s(u, w), by simpa [Sym2.mk_isDiag_iff] using huwK.ne⟩
        ((T.mem_edgeSet).mpr huwT) (Or.inl rfl)
      have hg2 := hmem ⟨s(v, w), by simpa [Sym2.mk_isDiag_iff] using hvwK.ne⟩
        ((T.mem_edgeSet).mpr hvwT) (Or.inr rfl)
      have hw : w ∉ e.1 := by rw [he0]; simp [Sym2.mem_iff, huwK.ne.symm, hvwK.ne.symm]
      rw [h_eq, Sym2.mem_iff] at he_ef hg1 hg2
      rcases he_ef with rfl | rfl <;> rcases hg1 with h1 | h1 <;> rcases hg2 with h2 | h2 <;>
        first
        | exact absurd (by rw [← congrArg Subtype.val h1]; exact Sym2.mem_mk_right _ _) hw
        | exact absurd (by rw [← congrArg Subtype.val h2]; exact Sym2.mem_mk_right _ _) hw
        | exact (Sym2.mem_iff.mp (by
            have hss : s(u, w) = s(v, w) := congrArg Subtype.val (h1.trans h2.symm)
            rw [← hss]; exact Sym2.mem_mk_left u w)).elim huvK.ne huwK.ne
    exact hno ⟨e₁, e₂, Mstar.adj_sub hefM, h_ef_sub e₁ (by rw [h_eq]; exact Sym2.mem_mk_left _ _),
      h_ef_sub e₂ (by rw [h_eq]; exact Sym2.mem_mk_right _ _)⟩
  have hsingle : ∀ ef : ↥M, 1 / (2 * (Real.log (m : ℝ)) ^ 4) ≤
      (G(Fin m, qThin)).real {T | X ef T = true} := fun ef ↦ by
    let H1 := SimpleGraph.fromEdgeSet (Subtype.val '' {g : V | g ∈ ef.1})
    let H2 := SimpleGraph.fromEdgeSet (Subtype.val '' {g : V | g ∈ S ef.1 ∧ g ∉ ef.1})
    have hdisj : Disjoint H1.edgeSet H2.edgeSet := by
      rw [fromEdgeSet_image_edgeSet, fromEdgeSet_image_edgeSet, Set.disjoint_left]
      rintro _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, hval⟩; exact hg₂.2 ((Subtype.ext hval.symm) ▸ hg₁)
    have hset_eq : {T : SimpleGraph (Fin m) | X ef T = true} =
        {T : SimpleGraph (Fin m) | H1 ≤ T ∧ Disjoint H2.edgeSet T.edgeSet} := by
      have hH1 : H1.edgeSet = Subtype.val '' {g : V | g ∈ ef.1} := fromEdgeSet_image_edgeSet _
      have hH2 : H2.edgeSet = Subtype.val '' {g : V | g ∈ S ef.1 ∧ g ∉ ef.1} :=
        fromEdgeSet_image_edgeSet _
      ext T; simp only [Set.mem_ofPred_eq, X, @decide_eq_true_iff _ (Classical.propDecidable _),
        good, ← edgeSet_subset_edgeSet, hH1, hH2, Set.disjoint_left]
      refine ⟨fun hg ↦ ⟨fun _ ⟨g, hge, hv⟩ ↦ hv ▸ (hg g (Finset.mem_biUnion.mpr
        ⟨g, Sym2.mem_toFinset.mpr hge, mem_triSet.mpr (Or.inl rfl)⟩)).mpr hge,
        fun _ ⟨g, ⟨hgS, hg_ef⟩, hv⟩ hT ↦ hg_ef ((hg g hgS).mp (hv ▸ hT))⟩,
        fun ⟨hsub, hdis⟩ g hgS ↦ ⟨fun hgT ↦ by_contra fun h ↦ hdis ⟨g, ⟨hgS, h⟩, rfl⟩ hgT,
          fun hg_ef ↦ hsub ⟨g, hg_ef, rfl⟩⟩⟩
    rw [hset_eq, SimpleGraph.binomialRandom_real_le_inter_disjoint qThin
      (Set.toFinite _) (Set.toFinite _) hdisj]
    have hH1_card : H1.edgeSet.ncard ≤ 2 := by
      rw [fromEdgeSet_image_edgeSet, Set.ncard_image_of_injective _ Subtype.val_injective,
        show {g : V | g ∈ ef.1} = (ef.1.toFinset : Set V) by ext; simp, Set.ncard_coe_finset,
        Sym2.card_toFinset]; split_ifs <;> omega
    have hH2_card : (H2.edgeSet.ncard : ℝ) ≤ 100 * Real.log (m : ℝ) := by
      rw [fromEdgeSet_image_edgeSet, Set.ncard_image_of_injective _ Subtype.val_injective]
      have hle : {g : V | g ∈ S ef.1 ∧ g ∉ ef.1}.ncard ≤ (S ef.1).card := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)
      exact (Nat.cast_le.mpr hle).trans (hS_card ef.1 (hMA ef.2))
    have hbern : (1 / 2 : ℝ) ≤ (1 - (qThin : ℝ)) ^ Nat.floor (100 * Real.log (m : ℝ)) := by
      have hl_pos : 0 < Real.log (m : ℝ) := by linarith
      have hmul_le : (Nat.floor (100 * Real.log (m : ℝ)) : ℝ) * (qThin : ℝ) ≤ 1 / 2 := by
        rw [hqt_eq]
        exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans
          (by field_simp [hl_pos.ne']; linarith)
      exact (by linarith : (1 / 2 : ℝ) ≤ 1 + (Nat.floor (100 * Real.log (m : ℝ)) : ℝ) *
        -(qThin : ℝ)).trans ((one_add_mul_le_pow (by linarith) _).trans_eq (by ring))
    exact (by rw [hqt_eq, div_pow, one_pow]; ring :
        1 / (2 * (Real.log (m : ℝ)) ^ 4) = (qThin : ℝ) ^ 2 * (1 / 2)).trans_le
      (mul_le_mul (pow_le_pow_of_le_one hqt_pos.le hqt_lt1.le hH1_card)
        (hbern.trans (pow_le_pow_of_le_one (sub_nonneg.mpr hqt_lt1.le) (by linarith)
          (Nat.le_floor hH2_card))) (by norm_num) (by positivity))
  have hprod_inter : (G(Fin m, qThin)).real (⋂ ef : ↥M, {T | X ef T = false}) =
      ∏ ef : ↥M, (G(Fin m, qThin)).real {T | X ef T = false} := by
    have h1 := hX_indep.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun _ ↦ ({false} : Set Bool)) (fun _ _ ↦ MeasurableSet.singleton false)
    rw [show (⋂ ef ∈ (Finset.univ : Finset ↥M), X ef ⁻¹' {false}) =
      ⋂ ef : ↥M, {T | X ef T = false} by ext T; simp] at h1
    simp only [measureReal_def, h1, ENNReal.toReal_prod]; rfl
  have hM_card_lb : M_sz / (5000 * (Real.log (m : ℝ)) ^ 2 + 1) ≤ (M.card : ℝ) := by
    have h1 : (Mstar.edgeSet.ncard : ℝ) ≤ (M.card : ℝ) * ((D : ℝ) + 1) := by
      rw [Set.ncard_eq_toFinset_card Mstar.edgeSet (Set.toFinite _)]; exact_mod_cast hMcard
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.floor_le (show 0 ≤ 5000 * (Real.log (m : ℝ)) ^ 2 by positivity),
      show (0 : ℝ) ≤ M.card from Nat.cast_nonneg _]
  calc (G(Fin m, qThin)).real {T | noPairSurvives Γ Kstar T}
      ≤ (G(Fin m, qThin)).real (⋂ ef : ↥M, {T | X ef T = false}) := measureReal_mono fun T hTnot ↦
          Set.mem_iInter.mpr fun ef ↦ Bool.eq_false_iff.mpr fun ht ↦
            hsurv_good ef T ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp ht) hTnot
    _ = ∏ ef : ↥M, (G(Fin m, qThin)).real {T | X ef T = false} := hprod_inter
    _ ≤ ∏ _ef : ↥M, Real.exp (-(1 / (2 * (Real.log (m : ℝ)) ^ 4))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun ef _ ↦ by
          rw [show {T : SimpleGraph (Fin m) | X ef T = false} = {T | X ef T = true}ᶜ by
            ext T; simp [Set.mem_compl_iff],
            probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
          linarith [hsingle ef, Real.add_one_le_exp (-(1 / (2 * (Real.log (m : ℝ)) ^ 4)))]
    _ = Real.exp (-((M.card : ℝ) / (2 * (Real.log (m : ℝ)) ^ 4))) := by
        simp [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(M_sz / (5000 * (Real.log (m : ℝ)) ^ 2 + 1) /
          (2 * (Real.log (m : ℝ)) ^ 4))) :=
        Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hM_card_lb (by positivity)))

private lemma prod_measureReal_event_le {α β : Type*}
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {E : Set (α × β)} (hmE : MeasurableSet E) {G : Set α} (hmG : MeasurableSet G)
    {B : ℝ} (hB : 0 ≤ B) (hG : μ₁.real Gᶜ ≤ B) (hcond : ∀ x ∈ G, μ₂.real (Prod.mk x ⁻¹' E) ≤ B) :
    (μ₁.prod μ₂).real E ≤ 2 * B := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hsub : E ⊆ (E ∩ (G ×ˢ Set.univ)) ∪ (Gᶜ ×ˢ Set.univ) := fun ⟨x, y⟩ hxy ↦
    if hx : x ∈ G then Or.inl ⟨hxy, hx, Set.mem_univ _⟩ else Or.inr ⟨hx, Set.mem_univ _⟩
  have hEG : (μ₁.prod μ₂).real (E ∩ (G ×ˢ Set.univ)) ≤ B := by
    rw [measureReal_def, Measure.prod_apply (hmE.inter (hmG.prod MeasurableSet.univ)),
      lintegral_fintype, ENNReal.toReal_sum fun _ _ ↦
        ENNReal.mul_ne_top (measure_ne_top μ₂ _) (measure_ne_top μ₁ _)]
    have hsum1 : ∑ x : α, μ₁.real {x} = 1 := by
      rw [← probReal_univ (μ := μ₁), measureReal_def, ← Finset.coe_univ (α := α),
        ← sum_measure_singleton (μ := μ₁), ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ₁ _]
      simp [measureReal_def]
    refine (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hsum1, one_mul])
    rw [ENNReal.toReal_mul, mul_comm, ← measureReal_def, ← measureReal_def]
    refine mul_le_mul_of_nonneg_left (if hx : x ∈ G then
      (measureReal_mono (Set.preimage_mono Set.inter_subset_left)).trans (hcond x hx) else by
      rw [show Prod.mk x ⁻¹' (E ∩ (G ×ˢ Set.univ)) = ∅ by ext y; simp [hx], measureReal_empty]
      exact hB) measureReal_nonneg
  have hGc : (μ₁.prod μ₂).real (Gᶜ ×ˢ Set.univ) ≤ B := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, probReal_univ, mul_one]; exact hG
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-- Core product-measure form of **Lemma `lemma: one connection survives`**: for fixed `γ > 0`,
eventually in `n`, for any graph `Γ` on non-diagonal pairs of `Fin (mParam n)` with
`γ * n ^ 2 ≤ e(Γ)` and `Δ(Γ) ≤ 4 * n ^ 2 / m ^ 2`, the probability under `(G(m, q*),
G(m, q_thin))` that `H*` satisfies the `20 log m` common-neighbor bound and yet
`deleteTriangleEdges (H* ⊓ thin)` contains no adjacent pair `{e, f} ∈ E(Γ)` is at most
`n ^ (-(2 * n))`. -/
theorem measureReal_one_connection_survives_prod {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ Γ : SimpleGraph {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag},
        γ * (n : ℝ) ^ 2 ≤ (Γ.edgeSet.ncard : ℝ) →
        (let _ := Classical.decRel Γ.Adj;
          (Γ.maxDegree : ℝ) ≤ 4 * (n : ℝ) ^ 2 / (mParam n : ℝ) ^ 2) →
        ((G(Fin (mParam n), qStarUnit n)).prod (G(Fin (mParam n), qThinUnit n))).real
          {KT | (let _ := Classical.decRel KT.1.Adj;
              ∀ u v, KT.1.Adj u v →
                ((Finset.univ.filter fun w ↦ KT.1.Adj u w ∧ KT.1.Adj v w).card : ℝ) ≤
                  20 * Real.log (mParam n : ℝ)) ∧
            ¬ ∃ e f, Γ.Adj e f ∧ e.1 ∈ (deleteTriangleEdges (KT.1 ⊓ KT.2)).edgeSet ∧
              f.1 ∈ (deleteTriangleEdges (KT.1 ⊓ KT.2)).edgeSet} ≤
          (n : ℝ) ^ (-(2 * (n : ℝ))) := by
  classical
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_inv_logm :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (mParam n : ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_mParam_atTop))
  have h_p16_lim :
      Tendsto (fun n : ℕ ↦ Real.log (mParam n : ℝ) ^ 16 / (mParam n : ℝ) ^ (1 / 2 : ℝ))
        atTop (nhds 0) :=
    (tendsto_log_pow_div_rpow 16 (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_mParam_atTop
  filter_upwards [eventually_mParam_bounds, eventually_log_mParam_bounds, eventually_probParams,
    hlog_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    h_inv_logm.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 200)),
    h_p16_lim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 300000)),
    ((tendsto_pow_atTop (by omega : 7 ≠ 0)).comp hlog_atTop).eventually
      (eventually_ge_atTop (1200 / γ)),
    hlog_atTop.eventually (eventually_ge_atTop (2 * 10 ^ 6 / γ)),
    eventually_ge_atTop 3] with n hm hlm hpr hl2 h_inv200 h_p16 h_gam1 h_gam2 hn3
  obtain ⟨hm_lb, hm_ub, _, _⟩ := hm
  obtain ⟨_, hqsU, hqtU, _, _, _, _, hqt_pos, hqt_lt1, _⟩ := hpr
  have hm1 : 1 ≤ mParam n := by omega
  have hm_pos : (0 : ℝ) < mParam n := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogm_pos : 0 < Real.log (mParam n : ℝ) := by linarith [hlm.1]
  have hlogm_ge200 : 200 ≤ Real.log (mParam n : ℝ) := by
    rw [div_le_div_iff₀ hlogm_pos (by norm_num)] at h_inv200; linarith
  have hqs_sq : (qStarUnit n : ℝ) ^ 2 = (mParam n : ℝ)⁻¹ := by
    rw [hqsU, qStarParam_def, Real.rpow_neg hm_pos.le, inv_pow,
      ← Real.rpow_natCast ((mParam n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hm_pos.le]; norm_num
  have hqt_eq : (qThinUnit n : ℝ) = 1 / (Real.log (mParam n : ℝ)) ^ 2 := by
    rw [hqtU, qThinParam_def]
  intro Γ hΓ_edges hΓ_deg
  let m := mParam n; let V := {e : Sym2 (Fin m) // ¬ e.IsDiag}
  let cH : Set (SimpleGraph (Fin m)) := {Kstar | ∃ Mstar : Γ.Subgraph, Mstar.IsMatching ∧
    Mstar.verts ⊆ {e : V | e.1 ∈ Kstar.edgeSet} ∧
    (qStarUnit n : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) / 20 ≤ (Mstar.edgeSet.ncard : ℝ)}
  let E : Set (SimpleGraph (Fin m) × SimpleGraph (Fin m)) :=
    {KT | triNbrBound m KT.1 ∧ noPairSurvives Γ KT.1 KT.2}
  change ((G(Fin m, qStarUnit n)).prod (G(Fin m, qThinUnit n))).real E ≤
    (n : ℝ) ^ (-(2 * (n : ℝ)))
  have hΔ_qs : (let _ := Classical.decRel Γ.Adj; (Γ.maxDegree : ℝ) * (qStarUnit n : ℝ) ≤ 1) := by
    have hn_m_le : (n : ℝ) / (m : ℝ) ≤ (Real.log (n : ℝ)) ^ 8 := by
      rw [div_le_iff₀ hm_pos]; rw [div_le_iff₀ (pow_pos hlogn_pos 8)] at hm_lb; linarith
    have hdeg_le : (let _ := Classical.decRel Γ.Adj;
        (Γ.maxDegree : ℝ) ≤ 262144 * (Real.log (m : ℝ)) ^ 16) :=
      hΓ_deg.trans (calc 4 * (n : ℝ) ^ 2 / (m : ℝ) ^ 2 = 4 * ((n : ℝ) / (m : ℝ)) ^ 2 := by ring
        _ ≤ 4 * ((Real.log (n : ℝ)) ^ 8) ^ 2 := by gcongr
        _ ≤ 4 * (2 * Real.log (m : ℝ)) ^ 16 := by rw [← pow_mul]; gcongr; linarith [hlm.1]
        _ = 262144 * (Real.log (m : ℝ)) ^ 16 := by ring)
    calc (let _ := Classical.decRel Γ.Adj; (Γ.maxDegree : ℝ) * (qStarUnit n : ℝ))
        ≤ 262144 * (Real.log (m : ℝ)) ^ 16 * ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
            rw [hqsU, qStarParam_def, Real.rpow_neg hm_pos.le]
            exact mul_le_mul_of_nonneg_right hdeg_le (by positivity)
      _ = 262144 * ((Real.log (m : ℝ)) ^ 16 / (m : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 1 := (mul_le_mul_of_nonneg_left h_p16 (by norm_num)).trans (by norm_num)
  have hcH_compl : (G(Fin m, qStarUnit n)).real cHᶜ ≤
      Real.exp (-(3 * (n : ℝ) * Real.log (n : ℝ))) := by
    let φ := graphToBoolEquiv (Fin m)
    have hcH_pre : cHᶜ = φ ⁻¹' {b : V → Bool | ∃ Mstar : Γ.Subgraph, Mstar.IsMatching ∧
        Mstar.verts ⊆ {e : V | b e = true} ∧
        (qStarUnit n : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) / 20 ≤ (Mstar.edgeSet.ncard : ℝ)}ᶜ := by
      ext Kstar; simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, cH, φ, m, V,
        graphToBoolEquiv_apply_eq_true]
    rw [hcH_pre, measureReal_def, ← Measure.map_apply φ.measurable (Set.toFinite _).measurableSet,
      map_graphToBoolEquiv_binomialRandom, ← measureReal_def]
    refine (measureReal_compl_exists_matching_le Γ (qStarUnit n) hΔ_qs).trans
      (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have h1 : (Real.log (n : ℝ)) ^ 8 / 2 ≤ (n : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hm_pos]
      rw [le_div_iff₀ (pow_pos hlogn_pos 8)] at hm_ub; linarith
    have h2 : (1200 : ℝ) ≤ γ * (Real.log (n : ℝ)) ^ 7 := (div_le_iff₀' hγ).mp h_gam1
    calc 3 * (n : ℝ) * Real.log (n : ℝ)
        = 1200 * ((n : ℝ) * Real.log (n : ℝ)) / 400 := by ring
      _ ≤ γ * (Real.log (n : ℝ)) ^ 7 * ((n : ℝ) * Real.log (n : ℝ)) / 400 := by gcongr
      _ = γ * (n : ℝ) * ((Real.log (n : ℝ)) ^ 8 / 2) / 200 := by ring
      _ ≤ γ * (n : ℝ) * ((n : ℝ) / (m : ℝ)) / 200 := by gcongr
      _ = (m : ℝ)⁻¹ * (γ * (n : ℝ) ^ 2) / 200 := by ring
      _ ≤ (qStarUnit n : ℝ) ^ 2 * (Γ.edgeSet.ncard : ℝ) / 200 := by rw [hqs_sq]; gcongr
  have hcond_bound : ∀ Kstar ∈ cH, (G(Fin m, qThinUnit n)).real (Prod.mk Kstar ⁻¹' E) ≤
      Real.exp (-(3 * (n : ℝ) * Real.log (n : ℝ))) := by
    rintro Kstar ⟨Mstar, hMstar, hverts, hMcard⟩
    by_cases hT : triNbrBound m Kstar
    · have hM_sz : γ * (n : ℝ) ^ 2 / (20 * (m : ℝ)) ≤ (Mstar.edgeSet.ncard : ℝ) := by
        rw [hqs_sq] at hMcard
        exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ_edges
          (inv_nonneg.mpr hm_pos.le)) (by norm_num)).trans_eq' (by ring)).trans hMcard
      have hcond := cond_survives_le hm1 Kstar Γ hT hMstar hverts hlogm_ge200 hqt_eq
        hqt_pos hqt_lt1 hM_sz
      have hden : (20 * (m : ℝ)) * (5000 * (Real.log (m : ℝ)) ^ 2 + 1) *
          (2 * (Real.log (m : ℝ)) ^ 4) ≤ 400080 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
        have h1 : 5000 * (Real.log (m : ℝ)) ^ 2 + 1 ≤ 5001 * (Real.log (n : ℝ)) ^ 2 := by
          have hsq : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlogm_pos.le hlm.2 2
          nlinarith [hl2]
        have h2 : (Real.log (m : ℝ)) ^ 4 ≤ (Real.log (n : ℝ)) ^ 4 :=
          pow_le_pow_left₀ hlogm_pos.le hlm.2 4
        calc (20 * (m : ℝ)) * (5000 * (Real.log (m : ℝ)) ^ 2 + 1) *
              (2 * (Real.log (m : ℝ)) ^ 4)
            ≤ (20 * (2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 8)) *
                (5001 * (Real.log (n : ℝ)) ^ 2) * (2 * (Real.log (n : ℝ)) ^ 4) := by
              gcongr
          _ = 400080 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
              field_simp [hlogn_pos.ne']
              ring
      have hsub : Prod.mk Kstar ⁻¹' E ⊆ {T | noPairSurvives Γ Kstar T} := fun _ h ↦ h.2
      refine (measureReal_mono hsub).trans (hcond.trans (Real.exp_le_exp.mpr (neg_le_neg ?_)))
      have hgam' : (3 : ℝ) * 400080 ≤ γ * Real.log (n : ℝ) := by
        rw [← div_le_iff₀' hγ]
        exact (div_le_div_of_nonneg_right (by norm_num) hγ.le).trans h_gam2
      calc 3 * (n : ℝ) * Real.log (n : ℝ)
          = 3 * 400080 * ((n : ℝ) * Real.log (n : ℝ)) / 400080 := by ring
        _ ≤ γ * Real.log (n : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) / 400080 := by gcongr
        _ = γ * (n : ℝ) ^ 2 / (400080 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
            field_simp [hn_pos.ne', hlogn_pos.ne']
        _ ≤ γ * (n : ℝ) ^ 2 / ((20 * (m : ℝ)) * (5000 * (Real.log (m : ℝ)) ^ 2 + 1) *
              (2 * (Real.log (m : ℝ)) ^ 4)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = _ := by simp only [div_div, m]
    · rw [show Prod.mk Kstar ⁻¹' E = ∅ by ext T; simp only [Set.mem_preimage,
        Set.mem_empty_iff_false, iff_false, E, Set.mem_ofPred_eq]; exact fun h ↦ hT h.1,
        measureReal_empty]; exact Real.exp_nonneg _
  have hlog2 : Real.log 2 ≤ (n : ℝ) * Real.log (n : ℝ) :=
    (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n) : (2 : ℝ) ≤ n)).trans
      (le_mul_of_one_le_left hlogn_pos.le (by exact_mod_cast (by omega : 1 ≤ n)))
  have h2exp :
      2 * Real.exp (-(3 * (n : ℝ) * Real.log (n : ℝ))) ≤ (n : ℝ) ^ (-(2 * (n : ℝ))) := by
    rw [Real.rpow_def_of_pos hn_pos]
    calc 2 * Real.exp (-(3 * (n : ℝ) * Real.log (n : ℝ)))
        = Real.exp (Real.log 2) * Real.exp (-(3 * (n : ℝ) * Real.log (n : ℝ))) := by
            rw [Real.exp_log (by norm_num)]
      _ = Real.exp (Real.log 2 + -(3 * (n : ℝ) * Real.log (n : ℝ))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Real.log (n : ℝ) * -(2 * (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
  exact (prod_measureReal_event_le (Set.toFinite E).measurableSet (Set.toFinite cH).measurableSet
    (Real.exp_nonneg _) hcH_compl hcond_bound).trans h2exp

/-- Red-side survival lemma (`lemma: one connection survives`, `X = R`) on `sampleMeasure n`. -/
theorem measureReal_one_connection_survives_red {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ Γ : SimpleGraph {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag},
        γ * (n : ℝ) ^ 2 ≤ (Γ.edgeSet.ncard : ℝ) →
        (let _ := Classical.decRel Γ.Adj;
          (Γ.maxDegree : ℝ) ≤ 4 * (n : ℝ) ^ 2 / (mParam n : ℝ) ^ 2) →
        (sampleMeasure n).real
          {ω | ω ∈ eventTR n ∧ ¬ ∃ e f, Γ.Adj e f ∧
            e.1 ∈ ω.hRPrime.edgeSet ∧ f.1 ∈ ω.hRPrime.edgeSet} ≤
          (n : ℝ) ^ (-(2 * (n : ℝ))) := by
  classical
  filter_upwards [measureReal_one_connection_survives_prod hγ, eventually_ge_atTop 3]
    with n hprod hn3 Γ hΓ_edges hΓ_deg
  rw [show {ω : Sample n | ω ∈ eventTR n ∧ ¬ ∃ e f, Γ.Adj e f ∧
      e.1 ∈ ω.hRPrime.edgeSet ∧ f.1 ∈ ω.hRPrime.edgeSet} =
      (fun ω : Sample n ↦ (ω.hStarR, ω.thinR)) ⁻¹'
        {KT | triNbrBound (mParam n) KT.1 ∧ noPairSurvives Γ KT.1 KT.2} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_eventTR,
        Sample.hRPrime_def, Sample.hR_def, triNbrBound, noPairSurvives],
    measureReal_def, ← Measure.map_apply (fun _ _ ↦ Set.toFinite _ |>.measurableSet)
    (Set.toFinite _).measurableSet, map_hStarR_thinR_sampleMeasure hn3, ← measureReal_def]
  exact hprod Γ hΓ_edges hΓ_deg

/-- Blue-side survival lemma (`lemma: one connection survives`, `X = B`) on `sampleMeasure n`. -/
theorem measureReal_one_connection_survives_blue {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ Γ : SimpleGraph {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag},
        γ * (n : ℝ) ^ 2 ≤ (Γ.edgeSet.ncard : ℝ) →
        (let _ := Classical.decRel Γ.Adj;
          (Γ.maxDegree : ℝ) ≤ 4 * (n : ℝ) ^ 2 / (mParam n : ℝ) ^ 2) →
        (sampleMeasure n).real
          {ω | ω ∈ eventTB n ∧ ¬ ∃ e f, Γ.Adj e f ∧
            e.1 ∈ ω.hBPrime.edgeSet ∧ f.1 ∈ ω.hBPrime.edgeSet} ≤
          (n : ℝ) ^ (-(2 * (n : ℝ))) := by
  classical
  filter_upwards [measureReal_one_connection_survives_red hγ, eventually_ge_atTop 3]
    with n hred hn3 Γ hΓ_edges hΓ_deg
  rw [show {ω : Sample n | ω ∈ eventTB n ∧ ¬ ∃ e f, Γ.Adj e f ∧
      e.1 ∈ ω.hBPrime.edgeSet ∧ f.1 ∈ ω.hBPrime.edgeSet} =
      Sample.swapRB ⁻¹' {ω : Sample n | ω ∈ eventTR n ∧ ¬ ∃ e f, Γ.Adj e f ∧
        e.1 ∈ ω.hRPrime.edgeSet ∧ f.1 ∈ ω.hRPrime.edgeSet} by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Sample.swapRB_hRPrime,
        ← swapRB_preimage_eventTR],
    (measurePreserving_swapRB hn3).measureReal_preimage
      (Set.toFinite _ |>.measurableSet.nullMeasurableSet)]
  exact hred Γ hΓ_edges hΓ_deg

end OneConnectionSurvives

end Papers.arxiv_2512_20392
