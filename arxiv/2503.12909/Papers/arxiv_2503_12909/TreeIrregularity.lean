module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Topological
   Indices With Degree Sequence $\mathscr{D}$ of Tree", arXiv:2503.12909,
   https://arxiv.org/abs/2503.12909. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12909.SpecialFamilies

/-!
# Tree Irregularity Extrema, Star and Path Characterizations, and Counterexamples

This module formalizes under standard Lean axioms the extremal bounds and equality
characterizations for the Albertson irregularity and $\sigma$-irregularity over finite trees from
Section 2 of Hamoud and Abdullah (`arXiv:2503.12909`), together with star-graph counterexamples
documenting the literal Albertson reading of `\label{proe1}` and the missing square exponent in
`\label{lem2}`.

## Main declarations

- **Tree Albertson irregularity bound, star characterization, and counterexamples**:
  `IsTree.albertsonIrregularity_le`, `albertsonIrregularity_starGraph`,
  `starGraph_fin_four_albertson_gt_even`, `starGraph_fin_five_albertson_gt_odd`,
  `IsTree.albertsonIrregularity_eq_max_iff`, `irrMax_isTree_fin`.
- **Tree $\sigma$-irregularity bounds, exponent counterexample, and star/path extrema**:
  `IsTree.sigmaIrregularity_eq_zero_of_card_two`, `sigmaMin_isTree_fin_two`,
  `sigmaIrregularity_starGraph`, `starGraph_fin_four_sigma_ne_linear`,
  `IsTree.sigmaIrregularity_le_mul_albertsonIrregularity`, `IsTree.sigmaIrregularity_le`,
  `IsTree.sigmaIrregularity_eq_max_iff`, `sigmaMax_isTree_fin`,
  `IsTree.two_le_sigmaIrregularity`, `sigmaMin_isTree_fin_of_three_le`.

## Source correspondence

Corresponds to Section 2 of `main.tex`:
- Counterexamples to the literal Albertson reading of `\label{proe1}` (`main.tex` L168–174):
  `starGraph_fin_four_albertson_gt_even`, `starGraph_fin_five_albertson_gt_odd`.
- Tree Albertson irregularity bound and unique star maximizer (`\label{lem1}`,
  `main.tex` L176–179): `IsTree.albertsonIrregularity_le`, `albertsonIrregularity_starGraph`,
  `IsTree.albertsonIrregularity_eq_max_iff`, `irrMax_isTree_fin`.
- Tree $\sigma$-irregularity bounds, edge-imbalance factor $n - 2$, and star/path extrema
  (`\label{lem2}`, `main.tex` L180–187): `IsTree.sigmaIrregularity_eq_zero_of_card_two`,
  `sigmaMin_isTree_fin_two`, `sigmaIrregularity_starGraph`, `starGraph_fin_four_sigma_ne_linear`,
  `IsTree.sigmaIrregularity_le_mul_albertsonIrregularity`, `IsTree.sigmaIrregularity_le`,
  `IsTree.sigmaIrregularity_eq_max_iff`, `sigmaMax_isTree_fin`,
  `IsTree.two_le_sigmaIrregularity`, `sigmaMin_isTree_fin_of_three_le`.

## Formalization Notes

In `arXiv:2503.12909`:
1. `\label{proe1}` (`main.tex` L168–174) introduces $\lambda(G)$ and $\bar{d}(G)$ in its
   hypothesis and writes $\mathrm{irr}(G)$ in the displayed piecewise formula
   $\frac{1}{4}n - \frac{1}{2}$ ($n$ even) and $\frac{1}{4}n - \frac{1}{2} + \frac{1}{4n}$
   ($n$ odd). For the literal Albertson index $\mathrm{irr}(G)$, the stars $S_4$
   ($\mathrm{irr}(S_4) = 6 > 1/2$) and $S_5$ ($\mathrm{irr}(S_5) = 12 > 4/5$) exceed both
   branches (`starGraph_fin_four_albertson_gt_even`, `starGraph_fin_five_albertson_gt_odd`); the
   formula holds for the Collatz–Sinogowitz spectral irregularity
   $\varepsilon(G) = \lambda_1(G) - \bar{d}(G)$ proved in `SpecialFamilies.lean`.
2. `\label{lem2}` (`main.tex` L180–186) writes $\sigma_{\max}(\mathcal{T}) = (n - 1)(n - 2)$ for
   $n \ge 3$, omitting the exponent $2$ on $(n - 2)^2$; on $n = 4$, $\sigma(S_4) = 12 \ne 6$
   (`starGraph_fin_four_sigma_ne_linear`), and the exact maximum over trees on $n \ge 3$ vertices
   is $(n - 1)(n - 2)^2$ (`IsTree.sigmaIrregularity_le`, `sigmaMax_isTree_fin`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2503_12909

/-! ### 1. Tree Albertson Irregularity Bound and Star Characterization -/

section TreeAlbertson

private lemma abs_sub_le_add_sub_two {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |(a : ℝ) - (b : ℝ)| ≤ (a : ℝ) + (b : ℝ) - 2 := by
  have ha' : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  have hb' : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tree_one_le_degree_of_two_le_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hV : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ T.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact Nat.succ_le_of_lt
    (lt_of_lt_of_le hT.connected.preconnected.minDegree_pos_of_nontrivial
      (T.minDegree_le_degree v))

private lemma tree_card_edgeFinset {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) : #T.edgeFinset = Fintype.card V - 1 := by
  have h := hT.card_edgeFinset; omega

private lemma tree_albertsonIrregularity_le_firstZagrebIndex_sub {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.albertsonIrregularity ≤ T.firstZagrebIndex - 2 * ((Fintype.card V - 1 : ℕ) : ℝ) := by
  have hedge_card := tree_card_edgeFinset hT
  have hle : T.albertsonIrregularity ≤
      T.edgeDegreeSum (fun x y ↦ (x : ℝ) + (y : ℝ) - 2) (fun _ _ ↦ by ring) := by
    refine T.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦ ?_
    have hu : 1 ≤ T.degree u := by
      rw [← T.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨v, (T.mem_neighborFinset u v).mpr huv⟩
    have hv : 1 ≤ T.degree v := by
      rw [← T.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨u, (T.mem_neighborFinset v u).mpr huv.symm⟩
    exact abs_sub_le_add_sub_two hu hv
  have hadd : T.edgeDegreeSum (fun x y ↦ (x : ℝ) + (y : ℝ) - 2) (fun _ _ ↦ by ring) +
      T.edgeDegreeSum (fun _ _ ↦ (2 : ℝ)) (fun _ _ ↦ rfl) = T.firstZagrebIndex := by
    rw [← T.edgeDegreeSum_add, SimpleGraph.firstZagrebIndex_def]
    exact T.edgeDegreeSum_congr _ _ fun _ _ _ ↦ by ring
  rw [T.edgeDegreeSum_const, hedge_card] at hadd
  linarith

private lemma tree_firstZagrebIndex_le_card_mul_sub_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hV : 2 ≤ Fintype.card V) :
    T.firstZagrebIndex ≤ (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) := by
  let n := Fintype.card V
  have hedge_card : #T.edgeFinset = n - 1 := tree_card_edgeFinset hT
  have hsum_deg : ∑ v : V, (T.degree v : ℝ) = 2 * ((n - 1 : ℕ) : ℝ) := by
    simpa [hedge_card] using congrArg (Nat.cast (R := ℝ)) T.sum_degrees_eq_twice_card_edges
  rw [T.firstZagrebIndex_eq_sum_degree_sq]
  calc ∑ v : V, (T.degree v : ℝ) ^ 2
      ≤ ∑ v : V, ((n : ℝ) * (T.degree v : ℝ) - ((n - 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hd1 : (1 : ℝ) ≤ (T.degree v : ℝ) :=
          Nat.one_le_cast.mpr (tree_one_le_degree_of_two_le_card hT hV v)
        have hdn : (T.degree v : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.le_sub_one_of_lt (T.degree_lt_card_verts v))
        have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        nlinarith [mul_nonneg (sub_nonneg.mpr hdn) (sub_nonneg.mpr hd1)]
    _ = (n : ℝ) * ∑ v : V, (T.degree v : ℝ) - (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by rw [hsum_deg]; ring

/-- Every finite tree `T` on `n = Fintype.card V ≥ 2` vertices satisfies
$\mathrm{irr}(T) \le (n - 1)(n - 2)$. -/
theorem IsTree.albertsonIrregularity_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hV : 2 ≤ Fintype.card V) :
    T.albertsonIrregularity ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) := by
  have h1 := tree_albertsonIrregularity_le_firstZagrebIndex_sub hT
  have h2 := tree_firstZagrebIndex_le_card_mul_sub_one hT hV
  have hn2 : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := by
    rw [Nat.cast_sub hV, Nat.cast_ofNat]
  rw [hn2]; linarith

/-- Exact Albertson irregularity of a star graph on `n = Fintype.card V ≥ 2` vertices:
$\mathrm{irr}(S_n) = (n - 1)(n - 2)$. -/
theorem albertsonIrregularity_starGraph {V : Type*} [Fintype V] [DecidableEq V] (c : V)
    (hV : 2 ≤ Fintype.card V) :
    (SimpleGraph.starGraph c).albertsonIrregularity =
      ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) := by
  let S := SimpleGraph.starGraph c
  have hcard : #S.edgeFinset = Fintype.card V - 1 :=
    tree_card_edgeFinset (SimpleGraph.isTree_starGraph c)
  rw [SimpleGraph.albertsonIrregularity_def]
  have hconst : S.edgeDegreeSum (fun x y ↦ |(x : ℝ) - (y : ℝ)|) (fun _ _ ↦ abs_sub_comm _ _) =
      S.edgeDegreeSum (fun _ _ ↦ ((Fintype.card V - 2 : ℕ) : ℝ)) (fun _ _ ↦ rfl) := by
    refine S.edgeDegreeSum_congr _ _ fun u v huv ↦ ?_
    obtain ⟨hne, hcenter⟩ := SimpleGraph.starGraph_adj.mp huv
    have hge : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
    rcases hcenter with rfl | rfl
    · rw [SimpleGraph.degree_starGraph_center, SimpleGraph.degree_starGraph_of_ne_center hne.symm,
        Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_sub hV,
        Nat.cast_one, Nat.cast_ofNat,
        show (Fintype.card V : ℝ) - 1 - 1 = (Fintype.card V : ℝ) - 2 by ring,
        abs_of_nonneg (by linarith)]
    · rw [SimpleGraph.degree_starGraph_of_ne_center hne, SimpleGraph.degree_starGraph_center,
        abs_sub_comm, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_sub hV,
        Nat.cast_one, Nat.cast_ofNat,
        show (Fintype.card V : ℝ) - 1 - 1 = (Fintype.card V : ℝ) - 2 by ring,
        abs_of_nonneg (by linarith)]
  rw [hconst, S.edgeDegreeSum_const, hcard]

/-- Even-order (`n = 4`) counterexample showing that the literal Albertson irregularity
$\mathrm{irr}(G)$ on trees exceeds $\frac{n}{4} - \frac{1}{2}$. -/
theorem starGraph_fin_four_albertson_gt_even :
    (SimpleGraph.starGraph (0 : Fin 4)).IsTree ∧
      (SimpleGraph.starGraph (0 : Fin 4)).albertsonIrregularity > (4 : ℝ) / 4 - 1 / 2 ∧
      irrMax (Set.univ : Set (SimpleGraph (Fin 4))) ≠ (4 : ℝ) / 4 - 1 / 2 := by
  have hval : (SimpleGraph.starGraph (0 : Fin 4)).albertsonIrregularity = 6 := by
    rw [albertsonIrregularity_starGraph (0 : Fin 4) (by simp)]
    simp [Fintype.card_fin]; norm_num
  have hle := le_irrMax (S := (Set.univ : Set (SimpleGraph (Fin 4))))
    (G := SimpleGraph.starGraph (0 : Fin 4)) (Set.mem_univ _)
  exact ⟨SimpleGraph.isTree_starGraph 0, by rw [hval]; norm_num,
    by rw [hval] at hle; linarith⟩

/-- Odd-order (`n = 5`) counterexample showing that the literal Albertson irregularity
$\mathrm{irr}(G)$ on trees exceeds $\frac{n}{4} - \frac{1}{2} + \frac{1}{4n}$. -/
theorem starGraph_fin_five_albertson_gt_odd :
    (SimpleGraph.starGraph (0 : Fin 5)).IsTree ∧
      (SimpleGraph.starGraph (0 : Fin 5)).albertsonIrregularity >
        (5 : ℝ) / 4 - 1 / 2 + 1 / (4 * 5) ∧
      irrMax (Set.univ : Set (SimpleGraph (Fin 5))) ≠ (5 : ℝ) / 4 - 1 / 2 + 1 / (4 * 5) := by
  have hval : (SimpleGraph.starGraph (0 : Fin 5)).albertsonIrregularity = 12 := by
    rw [albertsonIrregularity_starGraph (0 : Fin 5) (by simp)]
    simp [Fintype.card_fin]; norm_num
  have hle := le_irrMax (S := (Set.univ : Set (SimpleGraph (Fin 5))))
    (G := SimpleGraph.starGraph (0 : Fin 5)) (Set.mem_univ _)
  exact ⟨SimpleGraph.isTree_starGraph 0, by rw [hval]; norm_num,
    by rw [hval] at hle; linarith⟩

private lemma star_adj_iff_eq {V : Type*} (c u v : V) :
    ((u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)) ↔ u ≠ v ∧ (u = c ∨ v = c) := by
  constructor
  · rintro (⟨rfl, hne⟩ | ⟨rfl, hne⟩)
    · exact ⟨hne.symm, Or.inl rfl⟩
    · exact ⟨hne, Or.inr rfl⟩
  · rintro ⟨hne, rfl | rfl⟩
    · exact Or.inl ⟨rfl, hne.symm⟩
    · exact Or.inr ⟨rfl, hne⟩

/-- Among trees on `n = Fintype.card V ≥ 2` vertices, the upper bound
$\mathrm{irr}(T) = (n - 1)(n - 2)$ is attained if and only if `T` is a star graph. -/
theorem IsTree.albertsonIrregularity_eq_max_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hV : 2 ≤ Fintype.card V) :
    T.albertsonIrregularity =
      ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) ↔
      ∃ c : V, ∀ u v : V, T.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c) := by
  classical
  let n := Fintype.card V
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h1 := tree_albertsonIrregularity_le_firstZagrebIndex_sub hT
    have h2 := tree_firstZagrebIndex_le_card_mul_sub_one hT hV
    have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hV, Nat.cast_ofNat]
    have hM1_eq : T.firstZagrebIndex = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      change T.albertsonIrregularity = ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) at heq
      rw [hn2] at heq; linarith
    have hsum_eq : ∑ v : V, (T.degree v : ℝ) ^ 2 =
        ∑ v : V, ((n : ℝ) * (T.degree v : ℝ) - ((n - 1 : ℕ) : ℝ)) := by
      have hedge_card : #T.edgeFinset = n - 1 := tree_card_edgeFinset hT
      have hsum_deg : ∑ v : V, (T.degree v : ℝ) = 2 * ((n - 1 : ℕ) : ℝ) := by
        simpa [hedge_card] using congrArg (Nat.cast (R := ℝ)) T.sum_degrees_eq_twice_card_edges
      rw [← T.firstZagrebIndex_eq_sum_degree_sq, hM1_eq, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum_deg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (n : ℝ) * ((n - 1 : ℕ) : ℝ) =
        (n : ℝ) * (2 * ((n - 1 : ℕ) : ℝ)) - (n : ℝ) * ((n - 1 : ℕ) : ℝ)
      ring
    have hterm_le : ∀ v ∈ (Finset.univ : Finset V),
        (T.degree v : ℝ) ^ 2 ≤ (n : ℝ) * (T.degree v : ℝ) - ((n - 1 : ℕ) : ℝ) := fun v _ ↦ by
      have hd1 : (1 : ℝ) ≤ (T.degree v : ℝ) :=
        Nat.one_le_cast.mpr (tree_one_le_degree_of_two_le_card hT hV v)
      have hdn : (T.degree v : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.le_sub_one_of_lt (T.degree_lt_card_verts v))
      have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      nlinarith [mul_nonneg (sub_nonneg.mpr hdn) (sub_nonneg.mpr hd1)]
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq
    have hdeg_or : ∀ v : V, T.degree v = 1 ∨ T.degree v = n - 1 := fun v ↦ by
      have hv := hterm_eq v (Finset.mem_univ v)
      have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hfac : ((T.degree v : ℝ) - 1) * ((T.degree v : ℝ) - ((n - 1 : ℕ) : ℝ)) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hfac with h_one | h_max
      · exact Or.inl (Nat.cast_injective (R := ℝ) (by simpa using sub_eq_zero.mp h_one))
      · exact Or.inr (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp h_max))
    have hex_center : ∃ c : V, T.degree c = n - 1 := by
      by_cases hn_eq2 : n = 2
      · obtain ⟨c⟩ := hT.connected.nonempty
        exact ⟨c, (hdeg_or c).elim (fun _ ↦ by omega) id⟩
      · by_contra! hno
        have hall1 : ∀ v : V, T.degree v = 1 := fun v ↦ (hdeg_or v).resolve_right (hno v)
        have hshake := T.sum_degrees_eq_twice_card_edges
        have hedge_card := tree_card_edgeFinset hT
        simp only [hall1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hshake
        change n = 2 * #T.edgeFinset at hshake
        change #T.edgeFinset = n - 1 at hedge_card
        omega
    obtain ⟨c, hc_deg⟩ := hex_center
    have hc_univ : T.IsUniversal c := by
      have hsub : T.neighborFinset c ⊆ Finset.univ.erase c := fun v hv ↦
        Finset.mem_erase.mpr ⟨(T.ne_of_adj ((T.mem_neighborFinset c v).mp hv)).symm,
          Finset.mem_univ v⟩
      have hcard_eq : #(Finset.univ.erase c) ≤ #(T.neighborFinset c) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
          T.card_neighborFinset_eq_degree, hc_deg]
      have hnb_eq := Finset.eq_of_subset_of_card_le hsub hcard_eq
      intro v hvc
      exact (T.mem_neighborFinset c v).mp
        (hnb_eq ▸ Finset.mem_erase.mpr ⟨hvc.symm, Finset.mem_univ v⟩)
    have hT_star : T = SimpleGraph.starGraph c :=
      SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three hc_univ
        hT.isAcyclic.cliqueFree_three
    exact ⟨c, fun u v ↦ by rw [hT_star, SimpleGraph.starGraph_adj, star_adj_iff_eq]⟩
  · have hT_star : T = SimpleGraph.starGraph c := by
      ext u v; rw [hc u v, SimpleGraph.starGraph_adj, star_adj_iff_eq]
    let dStar : DecidableRel (SimpleGraph.starGraph c).Adj := inferInstance
    subst hT_star
    rw [SimpleGraph.albertsonIrregularity_congr_decidable (SimpleGraph.starGraph c) _ dStar]
    exact albertsonIrregularity_starGraph c hV

/-- For `2 ≤ n`, the maximum Albertson irregularity over all trees on `Fin n` equals
`(n - 1) * (n - 2)`. -/
theorem irrMax_isTree_fin {n : ℕ} (hn : 2 ≤ n) :
    irrMax {T : SimpleGraph (Fin n) | T.IsTree} = ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by
  let c₀ : Fin n := ⟨0, by omega⟩
  refine irrMax_eq_of_mem_of_le (G₀ := SimpleGraph.starGraph c₀)
    (SimpleGraph.isTree_starGraph c₀)
    (by simpa [Fintype.card_fin] using albertsonIrregularity_starGraph c₀ (by simpa using hn))
    fun T hT _ ↦ by
      simpa [Fintype.card_fin] using IsTree.albertsonIrregularity_le hT (by simpa using hn)

end TreeAlbertson

/-! ### 2. Tree $\sigma$-Irregularity Bounds, Counterexample, and Star/Path Extrema -/

section TreeSigma

/-- Every tree on `2` vertices is `1`-regular and hence has $\sigma(T) = 0$. -/
theorem IsTree.sigmaIrregularity_eq_zero_of_card_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hV : Fintype.card V = 2) :
    T.sigmaIrregularity = 0 := by
  have hreg : T.IsRegularOfDegree 1 := fun v ↦ by
    have h1 := tree_one_le_degree_of_two_le_card hT (by omega) v
    have hle : T.degree v < 2 := hV ▸ T.degree_lt_card_verts v
    omega
  exact hreg.sigmaIrregularity_eq_zero

/-- On `Fin 2`, `sigmaMin` over all trees equals `0`. -/
theorem sigmaMin_isTree_fin_two :
    sigmaMin {T : SimpleGraph (Fin 2) | T.IsTree} = 0 :=
  sigmaMin_eq_of_mem_of_ge (G₀ := SimpleGraph.starGraph (0 : Fin 2))
    (SimpleGraph.isTree_starGraph 0)
    (IsTree.sigmaIrregularity_eq_zero_of_card_two
      (SimpleGraph.isTree_starGraph (0 : Fin 2)) (Fintype.card_fin 2))
    fun T _ _ ↦ T.sigmaIrregularity_nonneg

/-- Exact $\sigma$-irregularity of a star graph on `n = Fintype.card V ≥ 2` vertices:
$\sigma(S_n) = (n - 1)(n - 2)^2$. -/
theorem sigmaIrregularity_starGraph {V : Type*} [Fintype V] [DecidableEq V] (c : V)
    (hV : 2 ≤ Fintype.card V) :
    (SimpleGraph.starGraph c).sigmaIrregularity =
      ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) ^ 2 := by
  let S := SimpleGraph.starGraph c
  have hcard : #S.edgeFinset = Fintype.card V - 1 :=
    tree_card_edgeFinset (SimpleGraph.isTree_starGraph c)
  rw [SimpleGraph.sigmaIrregularity_def]
  have hconst : S.edgeDegreeSum (fun x y ↦ ((x : ℝ) - (y : ℝ)) ^ 2) (fun _ _ ↦ by ring) =
      S.edgeDegreeSum (fun _ _ ↦ ((Fintype.card V - 2 : ℕ) : ℝ) ^ 2) (fun _ _ ↦ rfl) := by
    refine S.edgeDegreeSum_congr _ _ fun u v huv ↦ ?_
    obtain ⟨hne, hcenter⟩ := SimpleGraph.starGraph_adj.mp huv
    rcases hcenter with rfl | rfl
    · rw [SimpleGraph.degree_starGraph_center, SimpleGraph.degree_starGraph_of_ne_center hne.symm,
        Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_sub hV,
        Nat.cast_one, Nat.cast_ofNat]; ring
    · rw [SimpleGraph.degree_starGraph_of_ne_center hne, SimpleGraph.degree_starGraph_center,
        Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_sub hV,
        Nat.cast_one, Nat.cast_ofNat]; ring
  rw [hconst, S.edgeDegreeSum_const, hcard]

/-- Counterexample on `Fin 4` showing that $\sigma_{\max}(\mathcal{T})$ is `12` rather than the
unsquared expression `(4 - 1) * (4 - 2) = 6`. -/
theorem starGraph_fin_four_sigma_ne_linear :
    (SimpleGraph.starGraph (0 : Fin 4)).IsTree ∧
      (SimpleGraph.starGraph (0 : Fin 4)).sigmaIrregularity = 12 ∧
      sigmaMax {T : SimpleGraph (Fin 4) | T.IsTree} ≠ (4 - 1) * (4 - 2) := by
  have hsig : (SimpleGraph.starGraph (0 : Fin 4)).sigmaIrregularity = 12 := by
    rw [sigmaIrregularity_starGraph (0 : Fin 4) (by simp)]
    simp [Fintype.card_fin]; norm_num
  have hle : (SimpleGraph.starGraph (0 : Fin 4)).sigmaIrregularity ≤
      sigmaMax {T : SimpleGraph (Fin 4) | T.IsTree} :=
    le_sigmaMax (SimpleGraph.isTree_starGraph (0 : Fin 4))
  exact ⟨SimpleGraph.isTree_starGraph 0, hsig, by rw [hsig] at hle; linarith⟩

/-- On any finite tree `T` with `n = Fintype.card V ≥ 2` vertices, triangle-freeness bounds every
edge imbalance by `n - 2`, yielding $\sigma(T) \le (n - 2)\,\mathrm{irr}(T)$. -/
theorem IsTree.sigmaIrregularity_le_mul_albertsonIrregularity {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hV : 2 ≤ Fintype.card V) :
    T.sigmaIrregularity ≤ ((Fintype.card V - 2 : ℕ) : ℝ) * T.albertsonIrregularity := by
  classical
  rw [SimpleGraph.sigmaIrregularity_def, SimpleGraph.albertsonIrregularity_def,
    ← T.edgeDegreeSum_mul_left]
  refine T.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦ ?_
  have hdisj : Disjoint (T.neighborFinset u) (T.neighborFinset v) :=
    Finset.disjoint_left.mpr fun w hwu hwv ↦
      hT.isAcyclic.cliqueFree_three {u, v, w}
        (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨huv, (T.mem_neighborFinset u w).mp hwu, (T.mem_neighborFinset v w).mp hwv⟩)
  have hdeg_sum : T.degree u + T.degree v ≤ Fintype.card V := by
    rw [← T.card_neighborFinset_eq_degree u, ← T.card_neighborFinset_eq_degree v,
      ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hu1_r : (1 : ℝ) ≤ (T.degree u : ℝ) :=
    Nat.one_le_cast.mpr (tree_one_le_degree_of_two_le_card hT hV u)
  have hv1_r : (1 : ℝ) ≤ (T.degree v : ℝ) :=
    Nat.one_le_cast.mpr (tree_one_le_degree_of_two_le_card hT hV v)
  have habs_le : |(T.degree u : ℝ) - (T.degree v : ℝ)| ≤ ((Fintype.card V - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hV, Nat.cast_ofNat]
    have hsum_r : (T.degree u : ℝ) + (T.degree v : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hdeg_sum
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right habs_le (abs_nonneg _)

/-- Every finite tree `T` on `n = Fintype.card V ≥ 2` vertices satisfies
$\sigma(T) \le (n - 1)(n - 2)^2$. -/
theorem IsTree.sigmaIrregularity_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hV : 2 ≤ Fintype.card V) :
    T.sigmaIrregularity ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) ^ 2 := by
  calc T.sigmaIrregularity
      ≤ ((Fintype.card V - 2 : ℕ) : ℝ) * T.albertsonIrregularity :=
        IsTree.sigmaIrregularity_le_mul_albertsonIrregularity hT hV
    _ ≤ ((Fintype.card V - 2 : ℕ) : ℝ) *
          (((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (IsTree.albertsonIrregularity_le hT hV) (Nat.cast_nonneg _)
    _ = ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) ^ 2 := by ring

/-- Among trees on `n = Fintype.card V ≥ 3` vertices, the upper bound
$\sigma(T) = (n - 1)(n - 2)^2$ is attained if and only if `T` is a star graph. -/
theorem IsTree.sigmaIrregularity_eq_max_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hV : 3 ≤ Fintype.card V) :
    T.sigmaIrregularity =
      ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) ^ 2 ↔
      ∃ c : V, ∀ u v : V, T.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c) := by
  have hV2 : 2 ≤ Fintype.card V := by omega
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hstep1 := IsTree.sigmaIrregularity_le_mul_albertsonIrregularity hT hV2
    have hstep2 := IsTree.albertsonIrregularity_le hT hV2
    have hpos : (0 : ℝ) < ((Fintype.card V - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have halbertson_eq :
        T.albertsonIrregularity =
          ((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ) := by
      refine le_antisymm hstep2 (le_of_mul_le_mul_left ?_ hpos)
      calc ((Fintype.card V - 2 : ℕ) : ℝ) *
            (((Fintype.card V - 1 : ℕ) : ℝ) * ((Fintype.card V - 2 : ℕ) : ℝ))
          = T.sigmaIrregularity := by rw [heq]; ring
        _ ≤ ((Fintype.card V - 2 : ℕ) : ℝ) * T.albertsonIrregularity := hstep1
    exact (IsTree.albertsonIrregularity_eq_max_iff hT hV2).mp halbertson_eq
  · classical
    have hT_star : T = SimpleGraph.starGraph c := by
      ext u v; rw [hc u v, SimpleGraph.starGraph_adj, star_adj_iff_eq]
    let dStar : DecidableRel (SimpleGraph.starGraph c).Adj := inferInstance
    subst hT_star
    rw [SimpleGraph.sigmaIrregularity_congr_decidable (SimpleGraph.starGraph c) _ dStar]
    exact sigmaIrregularity_starGraph c hV2

/-- For `3 ≤ n`, the maximum $\sigma$-irregularity over all trees on `Fin n` equals
`(n - 1) * (n - 2) ^ 2`. -/
theorem sigmaMax_isTree_fin {n : ℕ} (hn : 3 ≤ n) :
    sigmaMax {T : SimpleGraph (Fin n) | T.IsTree} =
      ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ^ 2 := by
  have hn2 : 2 ≤ n := by omega
  let c₀ : Fin n := ⟨0, by omega⟩
  refine sigmaMax_eq_of_mem_of_le (G₀ := SimpleGraph.starGraph c₀)
    (SimpleGraph.isTree_starGraph c₀)
    (by simpa [Fintype.card_fin] using sigmaIrregularity_starGraph c₀ (by simpa using hn2))
    fun T hT _ ↦ by
      simpa [Fintype.card_fin] using IsTree.sigmaIrregularity_le hT (by simpa using hn2)

/-- Every finite tree `T` on `n = Fintype.card V ≥ 3` vertices is non-regular and has even positive
integer $\sigma$-irregularity, hence satisfies `2 ≤ T.sigmaIrregularity`. -/
theorem IsTree.two_le_sigmaIrregularity {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hV : 3 ≤ Fintype.card V) :
    2 ≤ T.sigmaIrregularity := by
  have hnot_reg : ¬ T.IsRegular := by
    rintro ⟨d, hd⟩
    have hshake := T.sum_degrees_eq_twice_card_edges
    have hedge_card := hT.card_edgeFinset
    simp only [hd.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hshake
    rcases d with _ | _ | d
    · omega
    · omega
    · nlinarith
  have hne0 : T.sigmaIrregularity ≠ 0 :=
    mt hT.connected.sigmaIrregularity_eq_zero_iff_isRegular.mp hnot_reg
  obtain ⟨m, hm⟩ := exists_nat_two_mul_sigmaIrregularity T
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [mul_zero, Nat.cast_zero] at hm; exact absurd hm hne0
    · exact hpos
  rw [hm]
  exact_mod_cast (by omega : 2 ≤ 2 * m)

/-- For `3 ≤ n`, the minimum $\sigma$-irregularity over all trees on `Fin n` equals `2`, attained
by `SimpleGraph.pathGraph n`. -/
theorem sigmaMin_isTree_fin_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    sigmaMin {T : SimpleGraph (Fin n) | T.IsTree} = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hpath_tree : (SimpleGraph.pathGraph n).IsTree :=
    ⟨⟨SimpleGraph.preconnected_pathGraph n⟩, SimpleGraph.isAcyclic_pathGraph n⟩
  refine sigmaMin_eq_of_mem_of_ge (G₀ := SimpleGraph.pathGraph n) hpath_tree
    (SimpleGraph.sigmaIrregularity_pathGraph_of_three_le hn)
    fun T hT _ ↦ IsTree.two_le_sigmaIrregularity hT (by simpa using hn)

end TreeSigma

end Papers.arxiv_2503_12909
