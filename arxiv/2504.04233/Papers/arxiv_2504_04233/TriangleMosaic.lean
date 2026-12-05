module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin R. Saoub, Michael Weselcouch, Trey
   Wilhoit, Jackson Wills, "The Flood Polynomial of a Graph", arXiv:2504.04233,
   https://arxiv.org/abs/2504.04233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2504_04233.Compositions
public import Papers.arxiv_2504_04233.FloodPolynomial

/-!
# Triangle Mosaic Graphs, Diameter, and Flood Polynomial

Formalizes Example 2.11 (`\label{diameter}`) and Section 4.3 (`\label{triangle graph}`) of
`arXiv:2504.04233` under standard Lean axioms: the triangle mosaic graph family $T_n$,
connectedness, exact distances and diameter $\lfloor n / 2 \rfloor$, step-by-step flooding from
$\{v_1, v_2\}$, the consecutive-vertex flooding lemma, the distance-$4$ characterization of
flooding cascade sets, and the $\mathrm{COMP}(n, 4)$ formula for the flood polynomial $F_{T_n}(x)$.

## Main declarations

- **Graph definition and adjacency**: `Papers.«arxiv-2504.04233».triangleMosaicGraph`,
  `triangleMosaicGraph_def`, `triangleMosaicGraph_adj`, `instDecidableRelTriangleMosaicGraphAdj`.
- **Example 2.11 (diameter and $\{0, 1\}$ cascade)**: `connected_triangleMosaicGraph`,
  `edist_triangleMosaicGraph`, `dist_triangleMosaicGraph`, `ediam_triangleMosaicGraph`,
  `diam_triangleMosaicGraph`, `mem_cascadeSeq_triangleMosaicGraph_pair_zero_one`,
  `isFloodingCascadeSet_triangleMosaicGraph_pair_zero_one`.
- **Section 4.3 flooding characterization**:
  `isFloodingCascadeSet_triangleMosaicGraph_of_consecutive`,
  `isFloodingCascadeSet_triangleMosaicGraph_iff`.
- **$\mathrm{COMP}(n, 4)$ and flood polynomial**: `compFourPred`, `compFourFinset`,
  `triangleMosaicFloodEquivCompFour`, `floodPolynomial_triangleMosaicGraph`.

## Source correspondence

Formalizes Example 2.11 (`\label{diameter}`) and Section 4.3 (`\label{triangle graph}`,
`\label{triangle mosaic flood condition}`, `\label{distance of 4 condition}`, $\mathrm{COMP}(n, 4)$,
and the flood polynomial formula for $T_n$) of `arXiv:2504.04233`
(`main.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2504_04233

open SimpleGraph

section TriangleMosaicGraph

/-- The triangle mosaic graph $T_n$ on `Fin n`, where distinct vertices $u, v$ are adjacent iff
$|(u : \mathbb{Z}) - (v : \mathbb{Z})| \le 2$. -/
def triangleMosaicGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u : ℤ) - (v : ℤ)).natAbs ≤ 2
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [← Int.natAbs_neg, neg_sub]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma triangleMosaicGraph_def (n : ℕ) :
    triangleMosaicGraph n =
      { Adj := fun u v ↦ u ≠ v ∧ ((u : ℤ) - (v : ℤ)).natAbs ≤ 2
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [← Int.natAbs_neg, neg_sub]⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] lemma triangleMosaicGraph_adj {n : ℕ} {u v : Fin n} :
    (triangleMosaicGraph n).Adj u v ↔ u ≠ v ∧ ((u : ℤ) - (v : ℤ)).natAbs ≤ 2 := Iff.rfl

/- Global `DecidableRel` instance on `(triangleMosaicGraph n).Adj` is safe because it is keyed
on the project constant `triangleMosaicGraph` and cannot create typeclass diamonds. -/
/-- Adjacency in `triangleMosaicGraph n` is decidable. -/
instance instDecidableRelTriangleMosaicGraphAdj (n : ℕ) :
    DecidableRel (triangleMosaicGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u : ℤ) - (v : ℤ)).natAbs ≤ 2))

/-- Adjacency in `triangleMosaicGraph n` in terms of $1 \le |u - v| \le 2$. -/
lemma triangleMosaicGraph_adj_iff_abs_bounds {n : ℕ} {u v : Fin n} :
    (triangleMosaicGraph n).Adj u v ↔
      1 ≤ ((u : ℤ) - (v : ℤ)).natAbs ∧ ((u : ℤ) - (v : ℤ)).natAbs ≤ 2 := by
  rw [triangleMosaicGraph_adj, Fin.ne_iff_vne]
  omega

/-- Natural-number index characterization of adjacency in `triangleMosaicGraph n`. -/
lemma triangleMosaicGraph_adj_iff_nat {n : ℕ} {u v : Fin n} :
    (triangleMosaicGraph n).Adj u v ↔
      u ≠ v ∧ (u : ℕ) ≤ (v : ℕ) + 2 ∧ (v : ℕ) ≤ (u : ℕ) + 2 := by
  rw [triangleMosaicGraph_adj, and_congr_right_iff]
  intro _
  omega

end TriangleMosaicGraph

section DiameterAndExample211

private def triangleMosaicWalkOfLe {n : ℕ} (d : ℕ) (u v : Fin n)
    (huv : (u : ℕ) ≤ (v : ℕ)) (hd : (v : ℕ) - (u : ℕ) = d) :
    {w : (triangleMosaicGraph n).Walk u v // w.length = (d + 1) / 2} :=
  match d with
  | 0 =>
    have heq : u = v := Fin.ext (by omega)
    ⟨heq ▸ .nil, by subst heq; simp⟩
  | 1 =>
    have hadj : (triangleMosaicGraph n).Adj u v :=
      triangleMosaicGraph_adj.mpr ⟨Fin.ne_of_val_ne (by omega), by omega⟩
    ⟨.cons hadj .nil, by simp⟩
  | 2 =>
    have hadj : (triangleMosaicGraph n).Adj u v :=
      triangleMosaicGraph_adj.mpr ⟨Fin.ne_of_val_ne (by omega), by omega⟩
    ⟨.cons hadj .nil, by simp⟩
  | m + 3 =>
    let u' : Fin n := ⟨(u : ℕ) + 2, by have := v.isLt; omega⟩
    have hu' : (u' : ℕ) = (u : ℕ) + 2 := rfl
    have hadj : (triangleMosaicGraph n).Adj u u' :=
      triangleMosaicGraph_adj.mpr ⟨Fin.ne_of_val_ne (by omega), by omega⟩
    let recW := triangleMosaicWalkOfLe (m + 1) u' v (by omega) (by omega)
    ⟨.cons hadj recW.1, by simp [recW.2]; omega⟩

private def triangleMosaicWalk {n : ℕ} (u v : Fin n) :
    {w : (triangleMosaicGraph n).Walk u v // w.length = (((u : ℤ) - (v : ℤ)).natAbs + 1) / 2} :=
  if huv : (u : ℕ) ≤ (v : ℕ) then
    let res := triangleMosaicWalkOfLe ((v : ℕ) - (u : ℕ)) u v huv rfl
    ⟨res.1, by rw [res.2]; congr 1; omega⟩
  else
    let res := triangleMosaicWalkOfLe ((u : ℕ) - (v : ℕ)) v u (by omega) rfl
    ⟨res.1.reverse, by rw [Walk.length_reverse, res.2]; congr 1; omega⟩

private lemma natAbs_sub_le_two_mul_length {n : ℕ} {u v : Fin n}
    (w : (triangleMosaicGraph n).Walk u v) :
    ((u : ℤ) - (v : ℤ)).natAbs ≤ 2 * w.length := by
  induction w with
  | nil => simp
  | @cons x y z hxy _ ih =>
    have hstep : ((x : ℤ) - (y : ℤ)).natAbs ≤ 2 := (triangleMosaicGraph_adj.mp hxy).2
    rw [Walk.length_cons]
    omega

/-- Every pair of vertices in `triangleMosaicGraph n` is mutually reachable. -/
theorem reachable_triangleMosaicGraph {n : ℕ} (u v : Fin n) :
    (triangleMosaicGraph n).Reachable u v :=
  ⟨(triangleMosaicWalk u v).1⟩

/-- For `1 ≤ n`, `triangleMosaicGraph n` is connected. -/
theorem connected_triangleMosaicGraph {n : ℕ} (hn : 1 ≤ n) :
    (triangleMosaicGraph n).Connected := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact ⟨reachable_triangleMosaicGraph⟩

/-- Exact extended graph distance in `triangleMosaicGraph n`. -/
theorem edist_triangleMosaicGraph {n : ℕ} (u v : Fin n) :
    (triangleMosaicGraph n).edist u v = ((((u : ℤ) - (v : ℤ)).natAbs + 1) / 2 : ℕ) := by
  refine le_antisymm ?_ ?_
  · rw [← (triangleMosaicWalk u v).2]
    exact Walk.edist_le (triangleMosaicWalk u v).1
  · rw [edist_eq_sInf, le_sInf_iff]
    rintro _ ⟨w, rfl⟩
    exact Nat.cast_le.mpr (by have := natAbs_sub_le_two_mul_length w; omega)

/-- Exact graph distance in `triangleMosaicGraph n`. -/
theorem dist_triangleMosaicGraph {n : ℕ} (u v : Fin n) :
    (triangleMosaicGraph n).dist u v = (((u : ℤ) - (v : ℤ)).natAbs + 1) / 2 := by
  rw [SimpleGraph.dist, edist_triangleMosaicGraph, ENat.toNat_natCast]

/-- Exact extended diameter of `triangleMosaicGraph n`. -/
theorem ediam_triangleMosaicGraph (n : ℕ) :
    (triangleMosaicGraph n).ediam = (n / 2 : ℕ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ediam_eq_zero_of_subsingleton]; rfl
  · refine le_antisymm ?_ ?_
    · refine ediam_le_of_edist_le fun u v ↦ ?_
      rw [edist_triangleMosaicGraph]
      exact Nat.cast_le.mpr (by have := u.isLt; have := v.isLt; omega)
    · let u : Fin n := ⟨0, hn⟩
      let v : Fin n := ⟨n - 1, by omega⟩
      have hu : (u : ℕ) = 0 := rfl
      have hv : (v : ℕ) = n - 1 := rfl
      have huv : (triangleMosaicGraph n).edist u v = (n / 2 : ℕ) := by
        rw [edist_triangleMosaicGraph]
        congr 1
        omega
      exact huv ▸ edist_le_ediam

/-- The diameter of `triangleMosaicGraph n` is `n / 2`. -/
theorem diam_triangleMosaicGraph (n : ℕ) : (triangleMosaicGraph n).diam = n / 2 := by
  rw [SimpleGraph.diam, ediam_triangleMosaicGraph, ENat.toNat_natCast]

/-- Starting from $\{0, 1\}$ in `triangleMosaicGraph n`, vertex `i` enters the cascade sequence by
step `(i : ℕ) - 1`. -/
theorem mem_cascadeSeq_triangleMosaicGraph_pair_zero_one {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    i ∈ cascadeSeq (triangleMosaicGraph n) {⟨0, by omega⟩, ⟨1, hn⟩} ((i : ℕ) - 1) := by
  rcases i with ⟨k, hk⟩
  dsimp only
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | m
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · let u : Fin n := ⟨m, by omega⟩
      let w : Fin n := ⟨m + 1, by omega⟩
      have hu_val : (u : ℕ) = m := rfl
      have hw_val : (w : ℕ) = m + 1 := rfl
      have hm0 : u ∈ cascadeSeq (triangleMosaicGraph n) {⟨0, by omega⟩, ⟨1, hn⟩} m :=
        cascadeSeq_mono_nat _ _ (by omega) (ih m (by omega) (by omega))
      have hm1 : w ∈ cascadeSeq (triangleMosaicGraph n) {⟨0, by omega⟩, ⟨1, hn⟩} m := by
        simpa using ih (m + 1) (by omega) (by omega)
      rw [show m + 2 - 1 = m + 1 by omega, cascadeSeq_succ, mem_cascadeStep]
      exact Or.inr ⟨u, hm0, w, hm1, Fin.ne_of_val_ne (by omega),
        triangleMosaicGraph_adj.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), by dsimp; omega⟩,
        triangleMosaicGraph_adj.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), by dsimp; omega⟩⟩

/-- Starting from $\{0, 1\}$ in `triangleMosaicGraph n` (`2 ≤ n`), the final vertex `⟨n - 1, _⟩`
lies in step `n - 2`. -/
theorem last_mem_cascadeSeq_triangleMosaicGraph_pair_zero_one {n : ℕ} (hn : 2 ≤ n) :
    (⟨n - 1, by omega⟩ : Fin n) ∈
      cascadeSeq (triangleMosaicGraph n) {⟨0, by omega⟩, ⟨1, hn⟩} (n - 2) := by
  rw [show n - 2 = n - 1 - 1 by omega]
  exact mem_cascadeSeq_triangleMosaicGraph_pair_zero_one hn ⟨n - 1, by omega⟩

/-- Starting from $\{0, 1\}$ in `triangleMosaicGraph n` (`2 ≤ n`), all vertices lie in step
`n - 2`. -/
theorem cascadeSeq_triangleMosaicGraph_pair_zero_one_eq_univ {n : ℕ} (hn : 2 ≤ n) :
    cascadeSeq (triangleMosaicGraph n) {⟨0, by omega⟩, ⟨1, hn⟩} (n - 2) = Set.univ :=
  Set.eq_univ_of_forall fun i ↦
    cascadeSeq_mono_nat _ _ (by have := i.isLt; omega)
      (mem_cascadeSeq_triangleMosaicGraph_pair_zero_one hn i)

/-- For `2 ≤ n`, the two-element set $\{0, 1\}$ is a flooding cascade set of
`triangleMosaicGraph n`. -/
theorem isFloodingCascadeSet_triangleMosaicGraph_pair_zero_one {n : ℕ} (hn : 2 ≤ n) :
    IsFloodingCascadeSet (triangleMosaicGraph n) {⟨0, by omega⟩, ⟨1, hn⟩} := by
  rw [isFloodingCascadeSet_iff]
  exact Set.eq_univ_of_univ_subset
    ((cascadeSeq_triangleMosaicGraph_pair_zero_one_eq_univ hn) ▸
      cascadeSeq_subset_cascadeClosure _ _ (n - 2))

end DiameterAndExample211

section TriangleMosaicFlooding

/-- If `C` contains two consecutive vertices `⟨k, _⟩` and `⟨k + 1, _⟩` of
`triangleMosaicGraph n`, then `C` floods `triangleMosaicGraph n`. -/
theorem isFloodingCascadeSet_triangleMosaicGraph_of_consecutive {n : ℕ} (hn : 2 ≤ n) {k : ℕ}
    (hk : k + 1 < n) {C : Set (Fin n)} (hk0 : ⟨k, Nat.lt_of_succ_lt hk⟩ ∈ C)
    (hk1 : ⟨k + 1, hk⟩ ∈ C) : IsFloodingCascadeSet (triangleMosaicGraph n) C := by
  rcases eq_or_lt_of_le hn with rfl | _
  · have hk_eq : k = 0 := by omega
    subst hk_eq
    rw [isFloodingCascadeSet_iff]
    refine Set.eq_univ_of_forall fun x ↦ subset_cascadeClosure _ _ ?_
    rcases Fin.exists_iff.mp ⟨x, rfl⟩ with ⟨m, hm, rfl⟩
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · exact hk0
    · exact hk1
  · have hup : ∀ d : ℕ, (hd : k + d < n) →
        (⟨k + d, hd⟩ : Fin n) ∈ cascadeClosure (triangleMosaicGraph n) C := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro hd
        rcases d with _ | _ | m
        · exact subset_cascadeClosure _ _ hk0
        · exact subset_cascadeClosure _ _ hk1
        · let u : Fin n := ⟨k + m, by omega⟩
          let w : Fin n := ⟨k + m + 1, by omega⟩
          have hu_val : (u : ℕ) = k + m := rfl
          have hw_val : (w : ℕ) = k + m + 1 := rfl
          have hu : u ∈ cascadeClosure (triangleMosaicGraph n) C := ih m (by omega) (by omega)
          have hw : w ∈ cascadeClosure (triangleMosaicGraph n) C :=
            ih (m + 1) (by omega) (by omega)
          refine mem_cascadeClosure_of_adj hu hw (Fin.ne_of_val_ne (by omega)) ?_ ?_
          · exact triangleMosaicGraph_adj.mpr
              ⟨Fin.ne_of_val_ne (by dsimp only; omega), by dsimp only; omega⟩
          · exact triangleMosaicGraph_adj.mpr
              ⟨Fin.ne_of_val_ne (by dsimp only; omega), by dsimp only; omega⟩
    have hdown : ∀ d : ℕ, (hd : d ≤ k + 1) →
        (⟨k + 1 - d, by omega⟩ : Fin n) ∈ cascadeClosure (triangleMosaicGraph n) C := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro hd
        rcases d with _ | _ | m
        · simpa using subset_cascadeClosure _ _ hk1
        · convert subset_cascadeClosure _ _ hk0 using 2; omega
        · let u : Fin n := ⟨k + 1 - m, by omega⟩
          let w : Fin n := ⟨k + 1 - (m + 1), by omega⟩
          have hu_val : (u : ℕ) = k + 1 - m := rfl
          have hw_val : (w : ℕ) = k + 1 - (m + 1) := rfl
          have hu : u ∈ cascadeClosure (triangleMosaicGraph n) C := ih m (by omega) (by omega)
          have hw : w ∈ cascadeClosure (triangleMosaicGraph n) C :=
            ih (m + 1) (by omega) (by omega)
          refine mem_cascadeClosure_of_adj hu hw (Fin.ne_of_val_ne (by omega)) ?_ ?_
          · exact triangleMosaicGraph_adj.mpr
              ⟨Fin.ne_of_val_ne (by dsimp only; omega), by dsimp only; omega⟩
          · exact triangleMosaicGraph_adj.mpr
              ⟨Fin.ne_of_val_ne (by dsimp only; omega), by dsimp only; omega⟩
    rw [isFloodingCascadeSet_iff]
    refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hkx : k ≤ (x : ℕ)
    · have hx : x = ⟨k + ((x : ℕ) - k), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hx]
      exact hup ((x : ℕ) - k) (by have := x.isLt; omega)
    · have hx : x = ⟨k + 1 - (k + 1 - (x : ℕ)), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hx]
      exact hdown (k + 1 - (x : ℕ)) (by omega)

/-- For `2 ≤ n`, a subset `C : Set (Fin n)` floods `triangleMosaicGraph n` iff it contains two
vertices `i < j` with `j - i ≤ 4`. -/
theorem isFloodingCascadeSet_triangleMosaicGraph_iff {n : ℕ} (hn : 2 ≤ n) {C : Set (Fin n)} :
    IsFloodingCascadeSet (triangleMosaicGraph n) C ↔
      ∃ i j : Fin n, i < j ∧ (j : ℕ) - (i : ℕ) ≤ 4 ∧ i ∈ C ∧ j ∈ C := by
  constructor
  · intro hflood
    by_contra hno
    refine not_isFloodingCascadeSet_of_cascadeStep_subset Set.Subset.rfl ?_ ?_ hflood
    · rintro x (hx | ⟨u, hu, w, hw, hne, hxu, hxw⟩)
      · exact hx
      · exfalso
        have hdu : ((x : ℤ) - (u : ℤ)).natAbs ≤ 2 := (triangleMosaicGraph_adj.mp hxu).2
        have hdw : ((x : ℤ) - (w : ℤ)).natAbs ≤ 2 := (triangleMosaicGraph_adj.mp hxw).2
        rcases lt_or_gt_of_ne hne with huw | hwu
        · exact hno ⟨u, w, huw, by omega, hu, hw⟩
        · exact hno ⟨w, u, hwu, by omega, hw, hu⟩
    · intro huniv
      let z : Fin n := ⟨0, by omega⟩
      let o : Fin n := ⟨1, hn⟩
      have hz : (z : ℕ) = 0 := rfl
      have ho : (o : ℕ) = 1 := rfl
      have h0 : z ∈ C := huniv ▸ Set.mem_univ _
      have h1 : o ∈ C := huniv ▸ Set.mem_univ _
      exact hno ⟨z, o, Fin.mk_lt_mk.mpr zero_lt_one, by omega, h0, h1⟩
  · rintro ⟨i, j, hij, hdiff, hi, hj⟩
    have hij_lt : (i : ℕ) < (j : ℕ) := hij
    have hj_lt : (j : ℕ) < n := j.isLt
    by_cases hconsec : (i : ℕ) + 1 = (j : ℕ)
    · have hi' : (⟨(i : ℕ), by omega⟩ : Fin n) ∈ C := by simpa using hi
      have hj' : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) ∈ C := by
        convert hj using 1; exact Fin.ext hconsec
      exact isFloodingCascadeSet_triangleMosaicGraph_of_consecutive hn (by omega) hi' hj'
    · let v : Fin n := ⟨(i : ℕ) + 1, by omega⟩
      let w : Fin n := ⟨(i : ℕ) + 2, by omega⟩
      have hv_val : (v : ℕ) = (i : ℕ) + 1 := rfl
      have hw_val : (w : ℕ) = (i : ℕ) + 2 := rfl
      have hw1 : w ∈ cascadeSeq (triangleMosaicGraph n) C 1 := by
        by_cases hwj : w = j
        · exact subset_cascadeSeq _ _ 1 (hwj ▸ hj)
        · rw [cascadeSeq_one, mem_cascadeStep]
          refine Or.inr ⟨i, hi, j, hj, Fin.ne_of_lt hij, ?_, ?_⟩
          · exact triangleMosaicGraph_adj.mpr ⟨Fin.ne_of_val_ne (by omega), by omega⟩
          · exact triangleMosaicGraph_adj.mpr ⟨hwj, by omega⟩
      have hi1 : i ∈ cascadeSeq (triangleMosaicGraph n) C 1 := subset_cascadeSeq _ _ 1 hi
      have hv2 : v ∈ cascadeSeq (triangleMosaicGraph n) C 2 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, cascadeSeq_succ, mem_cascadeStep]
        refine Or.inr ⟨i, hi1, w, hw1, Fin.ne_of_val_ne (by omega), ?_, ?_⟩
        · exact triangleMosaicGraph_adj.mpr ⟨Fin.ne_of_val_ne (by omega), by omega⟩
        · exact triangleMosaicGraph_adj.mpr ⟨Fin.ne_of_val_ne (by omega), by omega⟩
      have hi2 : i ∈ cascadeSeq (triangleMosaicGraph n) C 2 := subset_cascadeSeq _ _ 2 hi
      rw [← isFloodingCascadeSet_cascadeSeq_iff (triangleMosaicGraph n) C 2]
      exact isFloodingCascadeSet_triangleMosaicGraph_of_consecutive hn (k := (i : ℕ)) (by omega)
        (by simpa using hi2) hv2

end TriangleMosaicFlooding

section CompFourAndFloodPolynomial

/-- Predicate characterizing compositions $\alpha \vDash m$ that possess an interior block
($1 < k < \ell(\alpha)$ in $1$-based indexing) of size at most $4$. -/
def compFourPred {m : ℕ} (α : Composition m) : Prop :=
  ∃ k : Fin α.length, 0 < (k : ℕ) ∧ (k : ℕ) + 1 < α.length ∧ α.blocksFun k ≤ 4

lemma compFourPred_def {m : ℕ} (α : Composition m) :
    compFourPred α =
      (∃ k : Fin α.length, 0 < (k : ℕ) ∧ (k : ℕ) + 1 < α.length ∧ α.blocksFun k ≤ 4) := rfl

@[simp, grind =] lemma compFourPred_iff {m : ℕ} {α : Composition m} :
    compFourPred α ↔
      ∃ k : Fin α.length, 0 < (k : ℕ) ∧ (k : ℕ) + 1 < α.length ∧ α.blocksFun k ≤ 4 := Iff.rfl

instance instDecidablePredCompFourPred (m : ℕ) : DecidablePred (compFourPred (m := m)) :=
  fun α ↦ inferInstanceAs (Decidable
    (∃ k : Fin α.length, 0 < (k : ℕ) ∧ (k : ℕ) + 1 < α.length ∧ α.blocksFun k ≤ 4))

lemma compFourPred_iff_compDescentFinset {m : ℕ} {α : Composition m} :
    compFourPred α ↔
      ∃ i ∈ compDescentFinset α, ∃ j ∈ compDescentFinset α, i < j ∧ j - i ≤ 4 := by
  rw [compFourPred_iff, exists_internal_blocksFun_le_iff_compDescentFinset]

/-- The finset $\mathrm{COMP}(n, 4)$ of compositions $\alpha \vDash (n + 1)$ having an interior
block of size at most $4$. -/
def compFourFinset (n : ℕ) : Finset (Composition (n + 1)) :=
  Finset.univ.filter compFourPred

lemma compFourFinset_def (n : ℕ) :
    compFourFinset n = Finset.univ.filter compFourPred := rfl

@[simp, grind =] lemma mem_compFourFinset {n : ℕ} {α : Composition (n + 1)} :
    α ∈ compFourFinset n ↔ compFourPred α := by
  simp [compFourFinset]

/-- Map a finset `C : Finset (Fin n)` of $0$-based vertex indices to its $1$-based index finset
$S(C) \subseteq \{1, \dots, n\}$. -/
def triangleIndexFinset {n : ℕ} (C : Finset (Fin n)) : Finset ℕ :=
  C.map ⟨fun i : Fin n ↦ (i : ℕ) + 1,
    fun (_ _ : Fin n) (h : (_ : ℕ) + 1 = (_ : ℕ) + 1) ↦ Fin.ext (by omega)⟩

lemma triangleIndexFinset_def {n : ℕ} (C : Finset (Fin n)) :
    triangleIndexFinset C =
      C.map ⟨fun i : Fin n ↦ (i : ℕ) + 1,
        fun (_ _ : Fin n) (h : (_ : ℕ) + 1 = (_ : ℕ) + 1) ↦ Fin.ext (by omega)⟩ := rfl

@[simp, grind =] lemma mem_triangleIndexFinset {n : ℕ} {C : Finset (Fin n)} {x : ℕ} :
    x ∈ triangleIndexFinset C ↔ ∃ i ∈ C, (i : ℕ) + 1 = x := by
  rw [triangleIndexFinset_def, Finset.mem_map]
  rfl

@[simp] lemma card_triangleIndexFinset {n : ℕ} (C : Finset (Fin n)) :
    (triangleIndexFinset C).card = C.card := by
  rw [triangleIndexFinset_def, Finset.card_map]

lemma triangleIndexFinset_subset_Icc {n : ℕ} (C : Finset (Fin n)) :
    triangleIndexFinset C ⊆ Finset.Icc 1 n := by
  intro x hx
  rcases mem_triangleIndexFinset.mp hx with ⟨i, _, rfl⟩
  rw [Finset.mem_Icc]
  exact ⟨Nat.succ_pos _, i.isLt⟩

/-- For `2 ≤ n`, the descent-set bijection `compDescentEquiv (Nat.succ_pos n)` restricts to a
bijection between `floodFinsets (triangleMosaicGraph n)` and `compFourFinset n`. -/
noncomputable def triangleMosaicFloodEquivCompFour {n : ℕ} (hn : 2 ≤ n) :
    floodFinsets (triangleMosaicGraph n) ≃ compFourFinset n where
  toFun C :=
    ⟨(compDescentEquiv (Nat.succ_pos n)).symm
        ⟨triangleIndexFinset C.1, triangleIndexFinset_subset_Icc C.1⟩, by
      rw [mem_compFourFinset, compFourPred_iff, compDescentEquiv_symm_apply,
        exists_internal_blocksFun_compOfSubsetIcc_le_iff]
      obtain ⟨i, j, hij, hdiff, hi, hj⟩ :=
        (isFloodingCascadeSet_triangleMosaicGraph_iff hn).mp (mem_floodFinsets.mp C.2)
      refine ⟨(i : ℕ) + 1, mem_triangleIndexFinset.mpr ⟨i, hi, rfl⟩,
        (j : ℕ) + 1, mem_triangleIndexFinset.mpr ⟨j, hj, rfl⟩, ?_, ?_⟩
      · exact Nat.succ_lt_succ hij
      · have : (i : ℕ) < (j : ℕ) := hij
        omega⟩
  invFun α :=
    ⟨Finset.univ.filter fun i : Fin n ↦
        (i : ℕ) + 1 ∈ (compDescentEquiv (Nat.succ_pos n) α.1 : Finset ℕ), by
      rw [mem_floodFinsets, isFloodingCascadeSet_triangleMosaicGraph_iff hn]
      obtain ⟨a, ha, b, hb, hab, hdiff⟩ :=
        compFourPred_iff_compDescentFinset.mp (mem_compFourFinset.mp α.2)
      have haIcc : 1 ≤ a ∧ a ≤ n := by
        simpa using Finset.mem_Icc.mp (compDescentFinset_subset_Icc α.1 ha)
      have hbIcc : 1 ≤ b ∧ b ≤ n := by
        simpa using Finset.mem_Icc.mp (compDescentFinset_subset_Icc α.1 hb)
      let i : Fin n := ⟨a - 1, by omega⟩
      let j : Fin n := ⟨b - 1, by omega⟩
      have hi_val : (i : ℕ) = a - 1 := rfl
      have hj_val : (j : ℕ) = b - 1 := rfl
      refine ⟨i, j, Fin.mk_lt_mk.mpr (by omega), by omega, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter, compDescentEquiv_apply,
          show (i : ℕ) + 1 = a by omega]
        exact ⟨Finset.mem_univ _, ha⟩
      · rw [Finset.mem_coe, Finset.mem_filter, compDescentEquiv_apply,
          show (j : ℕ) + 1 = b by omega]
        exact ⟨Finset.mem_univ _, hb⟩⟩
  left_inv C := Subtype.ext <| by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, compDescentEquiv_apply,
      compDescentEquiv_symm_apply, compDescentFinset_compOfSubsetIcc, mem_triangleIndexFinset]
    exact ⟨fun ⟨j, hj, heq⟩ ↦ (Fin.ext (by omega) : j = i) ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
  right_inv α := Subtype.ext <| by
    have hsub : triangleIndexFinset
        (Finset.univ.filter fun i : Fin n ↦
          (i : ℕ) + 1 ∈ (compDescentEquiv (Nat.succ_pos n) α.1 : Finset ℕ)) =
        compDescentFinset α.1 := by
      ext x
      simp only [mem_triangleIndexFinset, compDescentEquiv_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
      · intro hx
        have hxIcc : 1 ≤ x ∧ x ≤ n := by
          simpa using Finset.mem_Icc.mp (compDescentFinset_subset_Icc α.1 hx)
        let i : Fin n := ⟨x - 1, by omega⟩
        have hi_val : (i : ℕ) = x - 1 := rfl
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by omega⟩
        rw [show (i : ℕ) + 1 = x by omega]
        exact hx
    dsimp only
    rw [compDescentEquiv_symm_apply]
    convert compOfSubsetIcc_compDescentFinset (Nat.succ_pos n) α.1 using 2

@[simp] lemma triangleMosaicFloodEquivCompFour_apply {n : ℕ} (hn : 2 ≤ n)
    (C : floodFinsets (triangleMosaicGraph n)) :
    (triangleMosaicFloodEquivCompFour hn C : Composition (n + 1)) =
      (compDescentEquiv (Nat.succ_pos n)).symm
        ⟨triangleIndexFinset C.1, triangleIndexFinset_subset_Icc C.1⟩ := rfl

lemma length_triangleMosaicFloodEquivCompFour {n : ℕ} (hn : 2 ≤ n)
    (C : floodFinsets (triangleMosaicGraph n)) :
    (triangleMosaicFloodEquivCompFour hn C : Composition (n + 1)).length - 1 =
      (C : Finset (Fin n)).card := by
  rw [triangleMosaicFloodEquivCompFour_apply, compDescentEquiv_symm_apply,
    length_compOfSubsetIcc, card_triangleIndexFinset]
  omega

/-- For `2 ≤ n`, the flood polynomial of `triangleMosaicGraph n` is
$F_{T_n}(x) = \sum_{\alpha \in \mathrm{COMP}(n, 4)} x^{\ell(\alpha) - 1}$. -/
theorem floodPolynomial_triangleMosaicGraph {n : ℕ} (hn : 2 ≤ n) :
    floodPolynomial (triangleMosaicGraph n) =
      ∑ α ∈ compFourFinset n, (Polynomial.X : Polynomial ℤ) ^ (α.length - 1) := by
  rw [floodPolynomial_def, ← Finset.sum_coe_sort (floodFinsets (triangleMosaicGraph n)),
    ← Finset.sum_coe_sort (compFourFinset n)]
  exact Fintype.sum_equiv (triangleMosaicFloodEquivCompFour hn) _ _ fun C ↦ by
    rw [length_triangleMosaicFloodEquivCompFour]

end CompFourAndFloodPolynomial

section Section43Examples

/-- Concrete checks on $T_6$ (`triangleMosaicGraph 6`): diameter $3$, flooding for distance-$4$ pair
$\{0, 4\}$, and non-flooding for distance-$5$ pair $\{0, 5\}$. -/
theorem triangleMosaicGraph_six_examples :
    (triangleMosaicGraph 6).diam = 3 ∧
      IsFloodingCascadeSet (triangleMosaicGraph 6) ({0, 4} : Set (Fin 6)) ∧
      ¬ IsFloodingCascadeSet (triangleMosaicGraph 6) ({0, 5} : Set (Fin 6)) := by
  refine ⟨by rw [diam_triangleMosaicGraph], ?_, ?_⟩
  · rw [isFloodingCascadeSet_triangleMosaicGraph_iff (by omega)]
    exact ⟨0, 4, by decide, by decide, Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl⟩
  · rw [isFloodingCascadeSet_triangleMosaicGraph_iff (by omega)]
    rintro ⟨i, j, hij, hdiff, hi, hj⟩
    rcases Set.mem_insert_iff.mp hi with rfl | hi' <;>
      rcases Set.mem_insert_iff.mp hj with rfl | hj'
    · exact absurd hij (lt_irrefl _)
    · rw [Set.mem_singleton_iff] at hj'; subst hj'; revert hdiff; decide
    · rw [Set.mem_singleton_iff] at hi'; subst hi'; revert hij; decide
    · rw [Set.mem_singleton_iff] at hi' hj'; subst hi' hj'; exact absurd hij (lt_irrefl _)

end Section43Examples

end Papers.arxiv_2504_04233
