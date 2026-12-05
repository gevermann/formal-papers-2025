module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth,
   Sandi Klavžar, Gang Zhang, "On $d$-distance $p$-packing domination number in strong
   products", arXiv:2510.02749, https://arxiv.org/abs/2510.02749. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PackingDomination

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Metric
import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Strong Grids and Strong Prisms

Exact determination of the $d$-distance $p$-packing domination number $\gamma_d^p$ for strong
grids $P_m \boxtimes P_n$ and strong prisms $P_m \boxtimes C_n$ when $p \le 2d$ (and
$\gamma_d^p(C_n) < \infty$ in the prism case), establishing sharpness of the general strong-product
upper bound $\gamma_d^p(G \boxtimes H) \le \gamma_d^p(G)\gamma_d^p(H)$.

## Main declarations

- `Papers.arxiv_2510_02749.theorem_4_1_grid`: $\gamma_d^p(P_m \boxtimes P_n) =
  \lceil m / (2d + 1) \rceil \lceil n / (2d + 1) \rceil$ for $p \le 2d$.
- `Papers.arxiv_2510_02749.theorem_4_1_prism`: $\gamma_d^p(P_m \boxtimes C_n) =
  \lceil m / (2d + 1) \rceil \lceil n / (2d + 1) \rceil$ for $n \ge 3$, $p \le 2d$, and
  $\gamma_d^p(C_n) < \infty$.
- `Papers.arxiv_2510_02749.theorem_4_1`: unified statement for strong grids and strong prisms.

## Source correspondence

Corresponds to Section 4 (`\label{sec:grids-prisms}`, Theorem 4.1 / `\label{thm:equality-grids}`)
of `submit.tex` (`arXiv:2510.02749`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_02749

open SimpleGraph
open PaperLib.SimpleGraph (edist_strongProd)

private lemma card_closedBallFinset_pathGraph_le (n d : ℕ) (x : Fin n) :
    ((pathGraph n).closedBallFinset x d).card ≤ 2 * d + 1 := by
  let S := (pathGraph n).closedBallFinset x d
  let f : S → Fin (2 * d + 1) := fun ⟨y, hy⟩ ↦ ⟨d + y.val - x.val, by
    rw [mem_closedBallFinset_pathGraph] at hy
    omega⟩
  have hinj : Function.Injective f := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
    rw [mem_closedBallFinset_pathGraph] at hy₁ hy₂
    have h1 : x.val ≤ d + y₁.val := by omega
    have h2 : x.val ≤ d + y₂.val := by omega
    have hval : x.val + (d + y₁.val - x.val) = x.val + (d + y₂.val - x.val) :=
      congrArg (fun z : Fin (2 * d + 1) ↦ x.val + z.val) heq
    rw [Nat.add_sub_of_le h1, Nat.add_sub_of_le h2] at hval
    exact Subtype.ext (Fin.ext (Nat.add_left_cancel hval))
  calc ((pathGraph n).closedBallFinset x d).card
      = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin (2 * d + 1)) := Fintype.card_le_of_injective f hinj
    _ = 2 * d + 1 := Fintype.card_fin _

private lemma card_closedBallFinset_cycleGraph_le (n d : ℕ) (x : Fin n) :
    ((cycleGraph n).closedBallFinset x d).card ≤ 2 * d + 1 := by
  have : NeZero n := x.neZero
  let S := (cycleGraph n).closedBallFinset x d
  let f : S → Fin (2 * d + 1) := fun ⟨y, hy⟩ ↦
    if h : (y - x).val ≤ d then ⟨(y - x).val, by omega⟩
    else ⟨d + (x - y).val, by
      rw [mem_closedBallFinset, edist_cycleGraph, cycleDist_def, Nat.cast_le] at hy
      have hmin := min_le_iff.mp hy
      omega⟩
  have hinj : Function.Injective f := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
    rw [mem_closedBallFinset, edist_cycleGraph, cycleDist_def, Nat.cast_le] at hy₁ hy₂
    have hmin₁ := min_le_iff.mp hy₁
    have hmin₂ := min_le_iff.mp hy₂
    by_cases h₁ : (y₁ - x).val ≤ d <;> by_cases h₂ : (y₂ - x).val ≤ d
    · simp only [f, h₁, ↓reduceDIte, h₂, Fin.mk.injEq] at heq
      have hsub : y₁ - x = y₂ - x := Fin.ext heq
      exact Subtype.ext (by simpa using congrArg (· + x) hsub)
    · have hne0 : (x - y₂).val ≠ 0 := fun h0 ↦ h₂ (by
        have : y₂ = x := (sub_eq_zero.mp (Fin.ext h0)).symm
        simp [this])
      simp only [f, h₁, ↓reduceDIte, h₂, Fin.mk.injEq] at heq
      omega
    · have hne0 : (x - y₁).val ≠ 0 := fun h0 ↦ h₁ (by
        have : y₁ = x := (sub_eq_zero.mp (Fin.ext h0)).symm
        simp [this])
      simp only [f, h₁, ↓reduceDIte, h₂, Fin.mk.injEq] at heq
      omega
    · simp only [f, h₁, ↓reduceDIte, h₂, Fin.mk.injEq] at heq
      have hsub : x - y₁ = x - y₂ := Fin.ext (by omega)
      exact Subtype.ext (by
        have := congrArg (x - ·) hsub
        simpa using this)
  calc ((cycleGraph n).closedBallFinset x d).card
      = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin (2 * d + 1)) := Fintype.card_le_of_injective f hinj
    _ = 2 * d + 1 := Fintype.card_fin _

private lemma ceil_div_le_of_le_mul {m k S : ℕ} (hk : 0 < k) (h : m ≤ S * k) :
    (m + (k - 1)) / k ≤ S := by
  have hlt : m + (k - 1) < k * (S + 1) := by
    calc m + (k - 1) ≤ S * k + (k - 1) := Nat.add_le_add_right h _
      _ < S * k + k := by omega
      _ = k * (S + 1) := by ring
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

private lemma ceil_div_le_of_isDistDominatingSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hball : ∀ x : V, (G.closedBallFinset x d).card ≤ 2 * d + 1)
    {S : Finset V} (hS : G.IsDistDominatingSet d (S : Set V)) :
    (Fintype.card V + 2 * d) / (2 * d + 1) ≤ S.card := by
  classical
  have hcov : (Finset.univ : Finset V) ⊆ S.biUnion fun x ↦ G.closedBallFinset x d := by
    intro v _
    obtain ⟨x, hx, hdx⟩ := hS v
    exact Finset.mem_biUnion.mpr ⟨x, hx, mem_closedBallFinset.mpr (by rw [edist_comm]; exact hdx)⟩
  have hcard : Fintype.card V ≤ S.card * (2 * d + 1) := by
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ ≤ (S.biUnion fun x ↦ G.closedBallFinset x d).card := Finset.card_le_card hcov
      _ ≤ ∑ x ∈ S, (G.closedBallFinset x d).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, (2 * d + 1) := Finset.sum_le_sum fun x _ ↦ hball x
      _ = S.card * (2 * d + 1) := by simp
  exact ceil_div_le_of_le_mul (by omega) hcard

private lemma le_card_filter_fst_le_of_isDistDominatingSet_pathGraph_strongProd
    {d m q : ℕ} (hm : 1 ≤ m) {W : Type*} {H : SimpleGraph W}
    (hH : ∀ T : Finset W, H.IsDistDominatingSet d (T : Set W) → q ≤ T.card)
    {S : Finset (Fin m × W)}
    (hS : (pathGraph m ⊠ H).IsDistDominatingSet d (S : Set (Fin m × W))) :
    q ≤ (S.filter fun z : Fin m × W ↦ z.1.val ≤ d).card := by
  classical
  let S₁ := S.filter fun z : Fin m × W ↦ z.1.val ≤ d
  have hdom : H.IsDistDominatingSet d ((S₁.image Prod.snd : Finset W) : Set W) := by
    intro w
    obtain ⟨⟨g, h⟩, hmem, hdist⟩ := hS (⟨0, hm⟩, w)
    rw [edist_strongProd, max_le_iff, edist_pathGraph] at hdist
    have hg : g.val ≤ d := by
      have hnat : Int.natAbs (((0 : ℕ) : ℤ) - (g.val : ℤ)) ≤ d := Nat.cast_le.mp hdist.1
      omega
    have hmem₁ : (g, h) ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hmem, hg⟩
    exact ⟨h, Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hmem₁), hdist.2⟩
  exact (hH (S₁.image Prod.snd) hdom).trans Finset.card_image_le

private lemma mul_le_card_of_isDistDominatingSet_pathGraph_strongProd
    (d m q : ℕ) {W : Type*} (H : SimpleGraph W)
    (hH : ∀ T : Finset W, H.IsDistDominatingSet d (T : Set W) → q ≤ T.card)
    (S : Finset (Fin m × W))
    (hS : (pathGraph m ⊠ H).IsDistDominatingSet d (S : Set (Fin m × W))) :
    ((m + 2 * d) / (2 * d + 1)) * q ≤ S.card := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hdiv : (0 + 2 * d) / (2 * d + 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv, zero_mul]
      exact Nat.zero_le _
    · have hS1 : q ≤ (S.filter fun z : Fin m × W ↦ z.1.val ≤ d).card :=
        le_card_filter_fst_le_of_isDistDominatingSet_pathGraph_strongProd hm_pos hH hS
      by_cases hm_le : m ≤ 2 * d + 1
      · have hdiv1 : 1 ≤ (m + 2 * d) / (2 * d + 1) := Nat.div_pos (by omega) (by omega)
        have hdiv2 : (m + 2 * d) / (2 * d + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hdiv : (m + 2 * d) / (2 * d + 1) = 1 := by omega
        rw [hdiv, one_mul]
        exact hS1.trans (Finset.card_filter_le _ _)
      · have hm_ge : 2 * d + 2 ≤ m := by omega
        set m' := m - (2 * d + 1)
        have hm'_lt : m' < m := by omega
        let p : Fin m × W → Prop := fun z ↦ z.1.val ≤ d
        let S₁ := S.filter p
        let S₂₃ := S.filter fun z ↦ ¬ p z
        let f : Fin m × W → Fin m' × W := fun z ↦ (⟨z.1.val - (2 * d + 1), by omega⟩, z.2)
        have hdom' :
            (pathGraph m' ⊠ H).IsDistDominatingSet d
              ((S₂₃.image f : Finset (Fin m' × W)) : Set (Fin m' × W)) := by
          rintro ⟨g', h'⟩
          let g₀ : Fin m := ⟨g'.val + (2 * d + 1), by omega⟩
          obtain ⟨⟨g, h⟩, hmem, hdist⟩ := hS (g₀, h')
          rw [edist_strongProd, max_le_iff, edist_pathGraph] at hdist
          have hnat : Int.natAbs ((g₀.val : ℤ) - (g.val : ℤ)) ≤ d := Nat.cast_le.mp hdist.1
          have hnp : ¬ p (g, h) := by
            dsimp [p, g₀] at *
            omega
          have hmem₂₃ : (g, h) ∈ S₂₃ := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hmem, hnp⟩
          refine ⟨f (g, h), Finset.mem_coe.mpr (Finset.mem_image_of_mem f hmem₂₃), ?_⟩
          rw [edist_strongProd, max_le_iff, edist_pathGraph]
          refine ⟨Nat.cast_le.mpr ?_, hdist.2⟩
          dsimp [f, g₀] at *
          omega
        have hih : ((m' + 2 * d) / (2 * d + 1)) * q ≤ (S₂₃.image f).card :=
          ih m' hm'_lt (S₂₃.image f) hdom'
        have hS₂₃ : ((m' + 2 * d) / (2 * d + 1)) * q ≤ S₂₃.card :=
          hih.trans Finset.card_image_le
        have hS₁' : q ≤ S₁.card := hS1
        have hpart : S₁.card + S₂₃.card = S.card :=
          Finset.card_filter_add_card_filter_not (s := S) p
        have hdiv : (m + 2 * d) / (2 * d + 1) = (m' + 2 * d) / (2 * d + 1) + 1 := by
          have heq : m + 2 * d = (m' + 2 * d) + (2 * d + 1) := by omega
          rw [heq, Nat.add_div_right _ (by omega)]
        rw [hdiv, Nat.add_mul, one_mul]
        omega

/-- Exact $d$-distance $p$-packing domination number of the strong grid $P_m \boxtimes P_n$ for
$p \le 2d$: $\gamma_d^p(P_m \boxtimes P_n) = \lceil m / (2d + 1) \rceil \lceil n / (2d + 1) \rceil$.
-/
theorem theorem_4_1_grid (m n d p : ℕ) (hp : p ≤ 2 * d) :
    (pathGraph m ⊠ pathGraph n).packingDomNum d p =
      ((((m + 2 * d) / (2 * d + 1)) * ((n + 2 * d) / (2 * d + 1)) : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · calc (pathGraph m ⊠ pathGraph n).packingDomNum d p
        ≤ (pathGraph m).packingDomNum d p * (pathGraph n).packingDomNum d p :=
          packingDomNum_strongProd_le (pathGraph m) (pathGraph n) d p
      _ = (((m + 2 * d) / (2 * d + 1) : ℕ) : ℕ∞) *
            (((n + 2 * d) / (2 * d + 1) : ℕ) : ℕ∞) := by
          rw [packingDomNum_pathGraph m d p hp, packingDomNum_pathGraph n d p hp]
      _ = ((((m + 2 * d) / (2 * d + 1)) * ((n + 2 * d) / (2 * d + 1)) : ℕ) : ℕ∞) := by
          rw [Nat.cast_mul]
  · refine le_packingDomNum_of_finset fun S hS ↦ Nat.cast_le.mpr ?_
    refine mul_le_card_of_isDistDominatingSet_pathGraph_strongProd
      d m ((n + 2 * d) / (2 * d + 1)) (pathGraph n) (fun T hT ↦ ?_) S hS.1
    simpa [Fintype.card_fin] using
      ceil_div_le_of_isDistDominatingSet (card_closedBallFinset_pathGraph_le n d) hT

/-- Exact $d$-distance $p$-packing domination number of the strong prism $P_m \boxtimes C_n$ for
$n \ge 3$ and $p \le 2d$ whenever $\gamma_d^p(C_n) < \infty$:
$\gamma_d^p(P_m \boxtimes C_n) = \lceil m / (2d + 1) \rceil \lceil n / (2d + 1) \rceil$. -/
theorem theorem_4_1_prism (m n d p : ℕ) (hn : 3 ≤ n) (hp : p ≤ 2 * d)
    (hfin : (cycleGraph n).packingDomNum d p < ⊤) :
    (pathGraph m ⊠ cycleGraph n).packingDomNum d p =
      ((((m + 2 * d) / (2 * d + 1)) * ((n + 2 * d) / (2 * d + 1)) : ℕ) : ℕ∞) := by
  have hcycle :
      (cycleGraph n).packingDomNum d p = (((n + 2 * d) / (2 * d + 1) : ℕ) : ℕ∞) := by
    by_cases hn2 : n ≤ 2 * d + 1
    · rw [packingDomNum_cycleGraph_of_le n d p hn hn2]
      have hdiv1 : 1 ≤ (n + 2 * d) / (2 * d + 1) := Nat.div_pos (by omega) (by omega)
      have hdiv2 : (n + 2 * d) / (2 * d + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hdiv : (n + 2 * d) / (2 * d + 1) = 1 := by omega
      rw [hdiv, Nat.cast_one]
    · have hn2' : 2 * d + 2 ≤ n := by omega
      rw [packingDomNum_cycleGraph n d p hn hp hn2'] at hfin ⊢
      split_ifs at hfin ⊢ with hcond
      · rfl
      · exact absurd hfin (lt_irrefl ⊤)
  refine le_antisymm ?_ ?_
  · calc (pathGraph m ⊠ cycleGraph n).packingDomNum d p
        ≤ (pathGraph m).packingDomNum d p * (cycleGraph n).packingDomNum d p :=
          packingDomNum_strongProd_le (pathGraph m) (cycleGraph n) d p
      _ = (((m + 2 * d) / (2 * d + 1) : ℕ) : ℕ∞) *
            (((n + 2 * d) / (2 * d + 1) : ℕ) : ℕ∞) := by
          rw [packingDomNum_pathGraph m d p hp, hcycle]
      _ = ((((m + 2 * d) / (2 * d + 1)) * ((n + 2 * d) / (2 * d + 1)) : ℕ) : ℕ∞) := by
          rw [Nat.cast_mul]
  · refine le_packingDomNum_of_finset fun S hS ↦ Nat.cast_le.mpr ?_
    refine mul_le_card_of_isDistDominatingSet_pathGraph_strongProd
      d m ((n + 2 * d) / (2 * d + 1)) (cycleGraph n) (fun T hT ↦ ?_) S hS.1
    simpa [Fintype.card_fin] using
      ceil_div_le_of_isDistDominatingSet (card_closedBallFinset_cycleGraph_le n d) hT

/-- Unified exact formula for the $d$-distance $p$-packing domination number of strong grids
$P_m \boxtimes P_n$ and strong prisms $P_m \boxtimes C_n$ ($n \ge 3$) when $p \le 2d$. -/
theorem theorem_4_1 (m n d p : ℕ) (hp : p ≤ 2 * d) :
    (pathGraph m ⊠ pathGraph n).packingDomNum d p =
        ((((m + 2 * d) / (2 * d + 1)) * ((n + 2 * d) / (2 * d + 1)) : ℕ) : ℕ∞) ∧
      (3 ≤ n → (cycleGraph n).packingDomNum d p < ⊤ →
        (pathGraph m ⊠ cycleGraph n).packingDomNum d p =
          ((((m + 2 * d) / (2 * d + 1)) * ((n + 2 * d) / (2 * d + 1)) : ℕ) : ℕ∞)) :=
  ⟨theorem_4_1_grid m n d p hp, fun hn hfin ↦ theorem_4_1_prism m n d p hn hp hfin⟩

end Papers.arxiv_2510_02749

end
