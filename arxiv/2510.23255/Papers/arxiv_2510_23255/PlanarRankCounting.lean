module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Takayuki Watanabe, "On the
   topology of the limit sets of non-autonomous iterated function systems", arXiv:2510.23255,
   https://arxiv.org/abs/2510.23255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23255.PlanarNerveStructure

/-!
# Planar Relative $H_1$ Cross-Edge Basis, Euler Rank Recurrences, and the $2 \times 2$ Count

Deterministic relative-$H_1$ and rank-counting theory of Section 6.4 of
`arXiv:2510.23255v2`, proved under standard Lean axioms:
- `pair_mem_nerveComplex_of_xiVertex_mem`: Lemma 6.17 (`lem:relativeC1`).
- `cubeAdjacent_and_unique_suffix_of_nerveComplex_of_noCorner`: Lemma 6.18 (`lem:adjacent`).
- `RelativeCrossEdgeSet`, `mem_relativeCrossEdgeSet_iff`,
  `relHomologyOneEquivCrossEdges_of_noCorner`,
  `finrank_subcomplexRelHomology_one_of_noCorner`: Lemma 6.19 (`lemma:relrativeH1`).
- `finrank_nerveComplex_one_sub_zero_recurrence`,
  `finrank_nerveComplex_zero_ell_diff_ge`,
  `natCard_relativeCrossEdgeSet_le`: Theorem 6.20 (`th:countingRanks`) and relative-edge upper
  bound (`L2383–2394`).
- `natCard_relativeCrossEdgeSet_two_by_two_codimOne`: Lemma 6.21 (`lem:2by2Mjkl`).

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  `\label{lem:relativeC1}` (`L2113–2129`), `\label{lem:adjacent}` (`L2132–2157`),
  `\label{lemma:relrativeH1}` (`L2159–2198`), `\label{th:countingRanks}` (`L2200–2267`),
  `\label{lem:2by2Mjkl}` (`L2269–2311`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_23255

open Filter Topology PreAbstractSimplicialComplex
open scoped NNReal

/-! ### 1. Lemmas 6.17–6.19 (`lem:relativeC1`, `lem:adjacent`, `lemma:relrativeH1`) and
Theorem 6.20 (`th:countingRanks`) -/

private lemma stageMap_fractalCubeNIFS_injective {d : ℕ} {n : Fin d → ℕ} (hn : ∀ r, 2 ≤ n r)
    (ω : ℕ → NonemptySubsets (CubeIndex n)) {j k : ℕ}
    (u : StageWord (fun s ↦ ↥(ω s).1) j k) :
    Function.Injective ((fractalCubeNIFS hn ω).stageMap u) := fun x y hxy ↦ by
  funext r
  have hr := congrArg (fun z : UnitCube d ↦ (z r : ℝ)) hxy
  rw [coe_stageMap_fractalCubeNIFS_apply hn ω u x r,
    coe_stageMap_fractalCubeNIFS_apply hn ω u y r] at hr
  have hp : (n r : ℝ) ^ (k - j) ≠ 0 := by have := hn r; positivity
  rw [div_eq_div_iff hp hp] at hr
  have h2 := mul_right_cancel₀ hp hr
  exact Subtype.ext (by linarith)

/-- **Lemma 6.17 (`lem:relativeC1`, `L2113–2129`)**: for $0 \le j \le k \le \ell$ (in particular
$0 \le j < k < \ell$), if `{xiVertex u v, xiVertex u v'} ∈ nerveComplex j ℓ`, then
`{v, v'} ∈ nerveComplex k ℓ` (and if `{xiVertex u v, xiVertex u v'}` is a `1`-simplex, so is
`{v, v'}`). -/
theorem pair_mem_nerveComplex_of_xiVertex_mem {d : ℕ} {n : Fin d → ℕ} (hn : ∀ r, 2 ≤ n r)
    (ω : ℕ → NonemptySubsets (CubeIndex n)) {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (u : StageWord (fun s ↦ ↥(ω s).1) j k)
    {v v' : StageWord (fun s ↦ ↥(ω s).1) k ℓ}
    (hmem : ({xiVertex hjk hkℓ u v, xiVertex hjk hkℓ u v'} : Finset _) ∈
      (fractalCubeNIFS hn ω).nerveComplex j ℓ) :
    ({v, v'} : Finset _) ∈ (fractalCubeNIFS hn ω).nerveComplex k ℓ := by
  let Φ := fractalCubeNIFS hn ω
  rw [Φ.pair_mem_nerveComplex_iff, Φ.stagePiece_def, Φ.stagePiece_def] at hmem ⊢
  rcases hmem with ⟨z, ⟨x, hx, hzx⟩, ⟨y, hy, hzy⟩⟩
  rw [Φ.stageMap_xiVertex hjk hkℓ u v] at hzx
  rw [Φ.stageMap_xiVertex hjk hkℓ u v'] at hzy
  have heq := stageMap_fractalCubeNIFS_injective hn ω u (hzx.trans hzy.symm)
  exact ⟨Φ.stageMap v x, ⟨x, hx, rfl⟩, ⟨y, hy, heq.symm⟩⟩

/-- **Lemma 6.18 (`lem:adjacent`, `L2132–2157`)**: under `SatisfiesNoCorner hn ω`, for
$j + 1 < \ell$, `i ≠ i'` in `StageWord ... j (j + 1)` and `v, v'` in `StageWord ... (j + 1) ℓ`, if
`{xiVertex i v, xiVertex i' v'} ∈ nerveComplex j ℓ`, then `i` and `i'` are `CubeAdjacent` AND for
every `v'' ≠ v'`, `{xiVertex i v, xiVertex i' v''} ∉ nerveComplex j ℓ`. -/
theorem cubeAdjacent_and_unique_suffix_of_nerveComplex_of_noCorner {n : Fin 2 → ℕ}
    (hn : ∀ r, 2 ≤ n r) {ω : ℕ → NonemptySubsets (CubeIndex n)} (hnc : SatisfiesNoCorner hn ω)
    {j ℓ : ℕ} (hjℓ : j + 1 ≤ ℓ)
    {i i' : StageWord (fun s ↦ ↥(ω s).1) j (j + 1)} (hi_ne : i ≠ i')
    {v v' : StageWord (fun s ↦ ↥(ω s).1) (j + 1) ℓ}
    (hmem : ({xiVertex (Nat.le_succ j) hjℓ i v, xiVertex (Nat.le_succ j) hjℓ i' v'} : Finset _) ∈
      (fractalCubeNIFS hn ω).nerveComplex j ℓ) :
    CubeAdjacent (stageWordOneEquiv (fun s ↦ ↥(ω s).1) j i).1
        (stageWordOneEquiv (fun s ↦ ↥(ω s).1) j i').1 ∧
      ∀ v'' : StageWord (fun s ↦ ↥(ω s).1) (j + 1) ℓ, v'' ≠ v' →
        ({xiVertex (Nat.le_succ j) hjℓ i v, xiVertex (Nat.le_succ j) hjℓ i' v''} : Finset _) ∉
          (fractalCubeNIFS hn ω).nerveComplex j ℓ := by
  let ia := stageWordOneEquiv (fun s ↦ ↥(ω s).1) j i
  let ib := stageWordOneEquiv (fun s ↦ ↥(ω s).1) j i'
  have hi_eq : i = stageWordSingle (I := fun s ↦ ↥(ω s).1) j ia :=
    ((stageWordOneEquiv (fun s ↦ ↥(ω s).1) j).symm_apply_apply i).symm.trans
      (stageWordOneEquiv_symm_apply (I := fun s ↦ ↥(ω s).1) j ia)
  have hi'_eq : i' = stageWordSingle (I := fun s ↦ ↥(ω s).1) j ib :=
    ((stageWordOneEquiv (fun s ↦ ↥(ω s).1) j).symm_apply_apply i').symm.trans
      (stageWordOneEquiv_symm_apply (I := fun s ↦ ↥(ω s).1) j ib)
  have hia_ne : ia.1 ≠ ib.1 := fun h ↦ hi_ne (by rw [hi_eq, hi'_eq, Subtype.ext h])
  have hw_ne : ∀ w : StageWord (fun s ↦ ↥(ω s).1) (j + 1) ℓ,
      xiVertex (Nat.le_succ j) hjℓ i v ≠ xiVertex (Nat.le_succ j) hjℓ i' w := fun w heq ↦ by
    have hsplit := congrArg (splitFst (Nat.le_succ j) hjℓ) heq
    rw [splitFst_xiVertex, splitFst_xiVertex] at hsplit
    exact hi_ne hsplit
  let m := ℓ - (j + 1)
  have hrel_pair : ∀ {w : StageWord (fun s ↦ ↥(ω s).1) (j + 1) ℓ},
      ({xiVertex (Nat.le_succ j) hjℓ i v, xiVertex (Nat.le_succ j) hjℓ i' w} : Finset _) ∈
        (fractalCubeNIFS hn ω).nerveComplex j ℓ →
      ∃ r : Fin 2,
        (((ia.1 r : ℕ) + 1 = (ib.1 r : ℕ) ∧
            subWordCoordIndex r v = n r ^ m - 1 ∧ subWordCoordIndex r w = 0) ∨
          ((ib.1 r : ℕ) + 1 = (ia.1 r : ℕ) ∧
            subWordCoordIndex r v = 0 ∧ subWordCoordIndex r w = n r ^ m - 1)) ∧
        ∀ s : Fin 2, s ≠ r →
          ia.1 s = ib.1 s ∧ subWordCoordIndex s v = subWordCoordIndex s w := by
    intro w hmem_w
    have hinter := (fractalCubeNIFS hn ω).pair_mem_nerveComplex_iff.mp hmem_w
    obtain ⟨r, hstep, heq_other⟩ :=
      subWordAdjacent_of_nonempty_inter_stagePiece hn hnc (hw_ne w) hinter
    have hdecomp_u : ∀ s : Fin 2,
        subWordCoordIndex s (xiVertex (Nat.le_succ j) hjℓ i v) =
          n s ^ m * (ia.1 s : ℕ) + subWordCoordIndex s v := fun s ↦ by
      rw [subWordCoordIndex_xiVertex hn s (Nat.le_succ j) hjℓ, hi_eq,
        subWordCoordIndex_stageWordSingle hn]
    have hdecomp_w : ∀ s : Fin 2,
        subWordCoordIndex s (xiVertex (Nat.le_succ j) hjℓ i' w) =
          n s ^ m * (ib.1 s : ℕ) + subWordCoordIndex s w := fun s ↦ by
      rw [subWordCoordIndex_xiVertex hn s (Nat.le_succ j) hjℓ, hi'_eq,
        subWordCoordIndex_stageWordSingle hn]
    have hlt_v : ∀ s : Fin 2, subWordCoordIndex s v < n s ^ m := fun s ↦
      subWordCoordIndex_lt hn s v
    have hlt_w : ∀ s : Fin 2, subWordCoordIndex s w < n s ^ m := fun s ↦
      subWordCoordIndex_lt hn s w
    have hpow_pos : ∀ s : Fin 2, 1 ≤ n s ^ m := fun s ↦
      Nat.one_le_pow m (n s) (by have := hn s; omega)
    have hother_split : ∀ s : Fin 2, s ≠ r →
        ia.1 s = ib.1 s ∧ subWordCoordIndex s v = subWordCoordIndex s w := fun s hs ↦ by
      have heq := heq_other s hs
      rw [hdecomp_u s, hdecomp_w s] at heq
      have hdiv := congrArg (· / n s ^ m) heq
      rw [Nat.mul_add_div (hpow_pos s), Nat.mul_add_div (hpow_pos s),
        Nat.div_eq_zero_iff.mpr (Or.inr (hlt_v s)),
        Nat.div_eq_zero_iff.mpr (Or.inr (hlt_w s)), add_zero, add_zero] at hdiv
      exact ⟨Fin.ext hdiv, by rw [hdiv] at heq; omega⟩
    have hia_ib_r : (ia.1 r : ℕ) ≠ (ib.1 r : ℕ) := fun hr_eq ↦ hia_ne <| funext fun s ↦ by
      by_cases hsr : s = r
      · subst s; exact Fin.ext hr_eq
      · exact (hother_split s hsr).1
    refine ⟨r, ?_, hother_split⟩
    rw [hdecomp_u r, hdecomp_w r] at hstep
    have hp := hpow_pos r; have hlv := hlt_v r; have hlw := hlt_w r
    rcases hstep with h1 | h2
    · have hle : (ia.1 r : ℕ) < (ib.1 r : ℕ) := by
        by_contra hge
        have hgt : (ib.1 r : ℕ) + 1 ≤ (ia.1 r : ℕ) := by omega
        have := Nat.mul_le_mul_left (n r ^ m) hgt
        nlinarith
      have hstep_i : (ia.1 r : ℕ) + 1 = (ib.1 r : ℕ) := by
        by_contra hne1
        have hgt : (ia.1 r : ℕ) + 2 ≤ (ib.1 r : ℕ) := by omega
        have := Nat.mul_le_mul_left (n r ^ m) hgt
        nlinarith
      rw [← hstep_i, Nat.mul_succ] at h1
      exact Or.inl ⟨hstep_i, by omega, by omega⟩
    · have hle : (ib.1 r : ℕ) < (ia.1 r : ℕ) := by
        by_contra hge
        have hgt : (ia.1 r : ℕ) + 1 ≤ (ib.1 r : ℕ) := by omega
        have := Nat.mul_le_mul_left (n r ^ m) hgt
        nlinarith
      have hstep_i : (ib.1 r : ℕ) + 1 = (ia.1 r : ℕ) := by
        by_contra hne1
        have hgt : (ib.1 r : ℕ) + 2 ≤ (ia.1 r : ℕ) := by omega
        have := Nat.mul_le_mul_left (n r ^ m) hgt
        nlinarith
      rw [← hstep_i, Nat.mul_succ] at h2
      exact Or.inr ⟨hstep_i, by omega, by omega⟩
  obtain ⟨r, hr_v', hother_v'⟩ := hrel_pair hmem
  refine ⟨⟨r, ?_, fun s hs ↦ (hother_v' s hs).1⟩, fun v'' hv'' hmem_v'' ↦ ?_⟩
  · rcases hr_v' with ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact Or.inl h
    · exact Or.inr h
  · obtain ⟨r2, hr_v'', hother_v''⟩ := hrel_pair hmem_v''
    have hr_eq : r2 = r := by
      by_contra hne_r
      have his := (hother_v' r2 hne_r).1
      rcases hr_v'' with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> rw [his] at h <;> omega
    subst r2
    refine hv'' (eq_of_forall_subWordCoordIndex_eq hn fun s ↦ ?_)
    by_cases hsr : s = r
    · subst s
      rcases hr_v' with ⟨h1, _, hw1⟩ | ⟨h1, _, hw1⟩ <;>
        rcases hr_v'' with ⟨h2, _, hw2⟩ | ⟨h2, _, hw2⟩ <;> omega
    · exact (hother_v'' s hsr).2.symm.trans (hother_v' s hsr).2

/-- Basis set of cross-block `1`-simplices of $\mathcal{N}_{j, \ell}$ outside
$\mathcal{M}_{j, j+1, \ell}$ in Lemma 6.19 (`lemma:relrativeH1`, `L2163–2165`). -/
abbrev RelativeCrossEdgeSet {n : Fin 2 → ℕ} (hn : ∀ r, 2 ≤ n r)
    (ω : ℕ → NonemptySubsets (CubeIndex n)) (j ℓ : ℕ) :
    Set (Finset (StageWord (fun s ↦ ↥(ω s).1) j ℓ)) :=
  {e | e ∈ (fractalCubeNIFS hn ω).nerveComplex j ℓ ∧ e.card = 2 ∧
    ∃ (hjℓ : j + 1 ≤ ℓ) (i i' : StageWord (fun s ↦ ↥(ω s).1) j (j + 1))
      (v v' : StageWord (fun s ↦ ↥(ω s).1) (j + 1) ℓ),
      i ≠ i' ∧
      CubeAdjacent (stageWordOneEquiv (fun s ↦ ↥(ω s).1) j i).1
        (stageWordOneEquiv (fun s ↦ ↥(ω s).1) j i').1 ∧
      e = {xiVertex (Nat.le_succ j) hjℓ i v, xiVertex (Nat.le_succ j) hjℓ i' v'}}

/-- Under `SatisfiesNoCorner hn ω` and `j + 1 ≤ ℓ`, a subset `e` belongs to
`RelativeCrossEdgeSet hn ω j ℓ` if and only if `(e ∈ N_{j,ℓ} ∧ e ∉ M_{j,j+1,ℓ}) ∧ e.card = 2`
(`L2180–2196`). -/
theorem mem_relativeCrossEdgeSet_iff {n : Fin 2 → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (hnc : SatisfiesNoCorner hn ω)
    {j ℓ : ℕ} (hjℓ : j + 1 ≤ ℓ)
    {e : Finset (StageWord (fun s ↦ ↥(ω s).1) j ℓ)} :
    e ∈ RelativeCrossEdgeSet hn ω j ℓ ↔
      (e ∈ (fractalCubeNIFS hn ω).nerveComplex j ℓ ∧
        e ∉ (fractalCubeNIFS hn ω).subcomplexMjkl (Nat.le_succ j) hjℓ) ∧ e.card = 2 := by
  classical
  let Φ := fractalCubeNIFS hn ω
  have _ : ∀ s : ℕ, Nonempty ↥(ω s).1 := fun s ↦ (ω s).2.to_subtype
  constructor
  · rintro ⟨heN, hcard2, _, i, i', v, v', hi_ne, _, rfl⟩
    refine ⟨⟨heN, fun heM ↦ ?_⟩, hcard2⟩
    rw [Φ.mem_subcomplexMjkl_iff] at heM
    obtain ⟨u, τ, _, hτ_img⟩ := heM
    have hmem1 : xiVertex (Nat.le_succ j) hjℓ i v ∈ τ.image (xiVertex (Nat.le_succ j) hjℓ u) := by
      rw [hτ_img]; exact Finset.mem_insert_self _ _
    have hmem2 :
        xiVertex (Nat.le_succ j) hjℓ i' v' ∈ τ.image (xiVertex (Nat.le_succ j) hjℓ u) := by
      rw [hτ_img]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_image.mp hmem1 with ⟨a, _, ha⟩
    rcases Finset.mem_image.mp hmem2 with ⟨b, _, hb⟩
    have hui : u = i := by
      have h := congrArg (splitFst (Nat.le_succ j) hjℓ) ha
      rwa [splitFst_xiVertex, splitFst_xiVertex] at h
    have hui' : u = i' := by
      have h := congrArg (splitFst (Nat.le_succ j) hjℓ) hb
      rwa [splitFst_xiVertex, splitFst_xiVertex] at h
    exact hi_ne (hui.symm.trans hui')
  · rintro ⟨⟨heN, heNotM⟩, hcard2⟩
    obtain ⟨w₁, w₂, hw_ne, rfl⟩ := Finset.card_eq_two.mp hcard2
    let i := splitFst (Nat.le_succ j) hjℓ w₁
    let v := splitSnd (Nat.le_succ j) hjℓ w₁
    let i' := splitFst (Nat.le_succ j) hjℓ w₂
    let v' := splitSnd (Nat.le_succ j) hjℓ w₂
    have hw₁ : xiVertex (Nat.le_succ j) hjℓ i v = w₁ := by
      dsimp only [i, v]; exact xiVertex_splitFst_splitSnd (Nat.le_succ j) hjℓ w₁
    have hw₂ : xiVertex (Nat.le_succ j) hjℓ i' v' = w₂ := by
      dsimp only [i', v']; exact xiVertex_splitFst_splitSnd (Nat.le_succ j) hjℓ w₂
    have hi_ne : i ≠ i' := fun hii' ↦ heNotM <| by
      rw [Φ.mem_subcomplexMjkl_iff]
      have hmem_xi : ({xiVertex (Nat.le_succ j) hjℓ i v, xiVertex (Nat.le_succ j) hjℓ i v'} :
          Finset _) ∈ Φ.nerveComplex j ℓ := by
        rw [hw₁, hii', hw₂]; exact heN
      refine ⟨i, {v, v'}, pair_mem_nerveComplex_of_xiVertex_mem hn ω (Nat.le_succ j) hjℓ i hmem_xi,
        ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩
        · exact Or.inl hw₁
        · exact Or.inr (hii' ▸ hw₂)
      · rintro (rfl | rfl)
        · exact ⟨v, Or.inl rfl, hw₁⟩
        · exact ⟨v', Or.inr rfl, hii' ▸ hw₂⟩
    have heN' : ({xiVertex (Nat.le_succ j) hjℓ i v, xiVertex (Nat.le_succ j) hjℓ i' v'} :
        Finset _) ∈ Φ.nerveComplex j ℓ := by
      rwa [hw₁, hw₂]
    obtain ⟨hadj, -⟩ := cubeAdjacent_and_unique_suffix_of_nerveComplex_of_noCorner hn hnc
      hjℓ hi_ne heN'
    exact ⟨heN, Finset.card_pair hw_ne, hjℓ, i, i', v, v', hi_ne, hadj, by rw [hw₁, hw₂]⟩

/-- **Lemma 6.19 (`lemma:relrativeH1`, `L2159–2198`)**: under `SatisfiesNoCorner hn ω` and
$j + 1 \le \ell$ (in particular $j + 1 < \ell$),
$H_1(\mathcal{N}_{j,\ell}, \mathcal{M}_{j,j+1,\ell}; G)$
is isomorphic to finitely supported `G`-chains on `RelativeCrossEdgeSet hn ω j ℓ` (in particular,
for `G = ℤ`, a free abelian group with basis `RelativeCrossEdgeSet hn ω j ℓ`). -/
def relHomologyOneEquivCrossEdges_of_noCorner {n : Fin 2 → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (hnc : SatisfiesNoCorner hn ω)
    {j ℓ : ℕ} (hjℓ : j + 1 ≤ ℓ)
    [LinearOrder (StageWord (fun s ↦ ↥(ω s).1) j ℓ)] (G : Type*) [AddCommGroup G] :
    (fractalCubeNIFS hn ω).SubcomplexRelHomology (Nat.le_succ j) hjℓ G 1 ≃ₗ[ℤ]
      (↥(RelativeCrossEdgeSet hn ω j ℓ) →₀ G) := by
  classical
  let Φ := fractalCubeNIFS hn ω
  have _ : ∀ s : ℕ, Nonempty ↥(ω s).1 := fun s ↦ (ω s).2.to_subtype
  have hV : (Φ.subcomplexMjkl (Nat.le_succ j) hjℓ).vertices =
      (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex.vertices := by
    rw [Φ.vertices_subcomplexMjkl (Nat.le_succ j) hjℓ]; simp
  have hdim : ∀ σ ∈ (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex, σ.card ≤ 2 :=
    fun _ hσ ↦ card_le_two_of_mem_nerveComplex_of_noCorner hn hnc hσ
  let idxEquiv : {e : Finset (StageWord (fun s ↦ ↥(ω s).1) j ℓ) //
      (e ∈ (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex ∧
        e ∉ Φ.subcomplexMjkl (Nat.le_succ j) hjℓ) ∧ e.card = 2} ≃
      ↥(RelativeCrossEdgeSet hn ω j ℓ) :=
    { toFun := fun e ↦ ⟨e.1, (mem_relativeCrossEdgeSet_iff hn hnc hjℓ).mpr e.2⟩
      invFun := fun e ↦ ⟨e.1, (mem_relativeCrossEdgeSet_iff hn hnc hjℓ).mp e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (orientedRelHomologyOneEquivEdgesOfVerticesEqOfCardLeTwo
    (Φ.subcomplexMjkl_le (Nat.le_succ j) hjℓ) hV hdim G).trans (Finsupp.domLCongr idxEquiv)

/-- Rank form of Lemma 6.19 (`lemma:relrativeH1`):
`Module.finrank ℤ H_1(N_{j,ℓ}, M_{j,j+1,ℓ}; ℤ) = Nat.card ↥(RelativeCrossEdgeSet hn ω j ℓ)`. -/
theorem finrank_subcomplexRelHomology_one_of_noCorner {n : Fin 2 → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (hnc : SatisfiesNoCorner hn ω)
    {j ℓ : ℕ} (hjℓ : j + 1 ≤ ℓ) :
    Module.finrank ℤ ((fractalCubeNIFS hn ω).SubcomplexRelHomology (Nat.le_succ j) hjℓ ℤ 1) =
      Nat.card ↥(RelativeCrossEdgeSet hn ω j ℓ) := by
  classical
  let Φ := fractalCubeNIFS hn ω
  have _ : ∀ s : ℕ, Nonempty ↥(ω s).1 := fun s ↦ (ω s).2.to_subtype
  have _ : ∀ s : ℕ, Finite ↥(ω s).1 := fun _ ↦ Set.toFinite _
  have _ : Finite (StageWord (fun s ↦ ↥(ω s).1) j ℓ) :=
    inferInstanceAs (Finite (∀ r : Fin (ℓ - j), ↥(ω (j + r.1)).1))
  have _ : Finite (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex.vertices := Set.toFinite _
  have hV : (Φ.subcomplexMjkl (Nat.le_succ j) hjℓ).vertices =
      (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex.vertices := by
    rw [Φ.vertices_subcomplexMjkl (Nat.le_succ j) hjℓ]; simp
  have hdim : ∀ σ ∈ (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex, σ.card ≤ 2 :=
    fun _ hσ ↦ card_le_two_of_mem_nerveComplex_of_noCorner hn hnc hσ
  rw [finrank_orientedRelHomology_one_of_vertices_eq_of_card_le_two
    (Φ.subcomplexMjkl_le (Nat.le_succ j) hjℓ) hV hdim]
  refine Nat.card_congr ?_
  exact
    { toFun := fun e ↦ ⟨e.1, (mem_relativeCrossEdgeSet_iff hn hnc hjℓ).mpr e.2⟩
      invFun := fun e ↦ ⟨e.1, (mem_relativeCrossEdgeSet_iff hn hnc hjℓ).mp e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Theorem 6.20, Part 1 (`th:countingRanks`, `L2200–2211`)**: under `SatisfiesNoCorner hn ω` and
$j + 1 \le \ell$ (in particular $j + 1 < \ell$),
$$\mathrm{rk}\,H_1(\mathcal{N}_{j,\ell}) - \mathrm{rk}\,H_0(\mathcal{N}_{j,\ell})
= \# I^{(j+1)} \cdot (\mathrm{rk}\,H_1(\mathcal{N}_{j+1,\ell}) -
  \mathrm{rk}\,H_0(\mathcal{N}_{j+1,\ell})) + \#\mathrm{RelativeCrossEdgeSet}(j, \ell).$$ -/
theorem finrank_nerveComplex_one_sub_zero_recurrence {n : Fin 2 → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (hnc : SatisfiesNoCorner hn ω)
    {j ℓ : ℕ} (hjℓ : j + 1 ≤ ℓ) :
    let Φ := fractalCubeNIFS hn ω
    (Module.finrank ℤ
        ((Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) : ℤ) -
      (Module.finrank ℤ
        ((Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) : ℤ) =
    (Nat.card ↥(ω j).1 : ℤ) *
      ((Module.finrank ℤ
          ((Φ.nerveComplex (j + 1) ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) : ℤ) -
        (Module.finrank ℤ
          ((Φ.nerveComplex (j + 1) ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) : ℤ)) +
      (Nat.card ↥(RelativeCrossEdgeSet hn ω j ℓ) : ℤ) := by
  classical
  intro Φ
  have _ : ∀ s : ℕ, Nonempty ↥(ω s).1 := fun s ↦ (ω s).2.to_subtype
  have _ : ∀ s : ℕ, Finite ↥(ω s).1 := fun _ ↦ Set.toFinite _
  have _ : Finite (StageWord (fun s ↦ ↥(ω s).1) j ℓ) :=
    inferInstanceAs (Finite (∀ r : Fin (ℓ - j), ↥(ω (j + r.1)).1))
  have _ : Finite (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex.vertices := Set.toFinite _
  have _ : Module.Free ℤ
      ((Φ.nerveComplex (j + 1) ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) :=
    moduleFree_nerveComplex_orientedHomology_of_noCorner hn hnc (j + 1) ℓ 1
  have _ : Module.Free ℤ
      ((Φ.nerveComplex (j + 1) ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) :=
    moduleFree_nerveComplex_orientedHomology_of_noCorner hn hnc (j + 1) ℓ 0
  have hV : (Φ.subcomplexMjkl (Nat.le_succ j) hjℓ).vertices =
      (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex.vertices := by
    rw [Φ.vertices_subcomplexMjkl (Nat.le_succ j) hjℓ]; simp
  have hdim : ∀ σ ∈ (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex, σ.card ≤ 2 :=
    fun _ hσ ↦ card_le_two_of_mem_nerveComplex_of_noCorner hn hnc hσ
  have heuler := euler_finrank_orientedPair_of_vertices_eq_of_card_le_two
    (Φ.subcomplexMjkl_le (Nat.le_succ j) hjℓ) hV hdim
  have hm1 := Φ.finrank_subcomplexMjkl_orientedHomology (Nat.le_succ j) hjℓ 1
  have hm0 := Φ.finrank_subcomplexMjkl_orientedHomology (Nat.le_succ j) hjℓ 0
  have hcard1 : Nat.card (StageWord (fun s ↦ ↥(ω s).1) j (j + 1)) = Nat.card ↥(ω j).1 :=
    Nat.card_congr (stageWordOneEquiv (fun s ↦ ↥(ω s).1) j)
  rw [hcard1] at hm1 hm0
  have hrel := finrank_subcomplexRelHomology_one_of_noCorner hn hnc hjℓ
  change Module.finrank ℤ (OrientedRelHomology _ _ _ ℤ 1) = _ at hrel
  rw [hm1, hm0, hrel] at heuler
  push_cast at heuler ⊢
  linarith

/-- **Theorem 6.20, Part 2 (`th:countingRanks`, `L2213–2222`)**: under `SatisfiesNoCorner hn ω`,
for every $\ell \ge 1$,
$$\mathrm{rk}\,H_1(\mathcal{N}_{0,\ell}) - \mathrm{rk}\,H_0(\mathcal{N}_{0,\ell}) \ge
  \Bigl(\prod_{j=0}^{\ell-2} \# I^{(j+1)}\Bigr) \cdot
  (\mathrm{rk}\,H_1(\mathcal{N}_{\ell-1,\ell}) - \mathrm{rk}\,H_0(\mathcal{N}_{\ell-1,\ell})).$$ -/
theorem finrank_nerveComplex_zero_ell_diff_ge {n : Fin 2 → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (hnc : SatisfiesNoCorner hn ω)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    let Φ := fractalCubeNIFS hn ω
    (∏ j ∈ Finset.range (ℓ - 1), (Nat.card ↥(ω j).1 : ℤ)) *
      ((Module.finrank ℤ
          ((Φ.nerveComplex (ℓ - 1) ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) : ℤ) -
        (Module.finrank ℤ
          ((Φ.nerveComplex (ℓ - 1) ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) : ℤ)) ≤
    (Module.finrank ℤ
        ((Φ.nerveComplex 0 ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) : ℤ) -
      (Module.finrank ℤ
        ((Φ.nerveComplex 0 ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) : ℤ) := by
  intro Φ
  let D (j : ℕ) : ℤ :=
    (Module.finrank ℤ
        ((Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) : ℤ) -
      (Module.finrank ℤ
        ((Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) : ℤ)
  have hstep : ∀ m : ℕ, m ≤ ℓ - 1 →
      (∏ j ∈ Finset.range m, (Nat.card ↥(ω j).1 : ℤ)) * D m ≤ D 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm_le : m ≤ ℓ - 1 := by omega
      have hrec := finrank_nerveComplex_one_sub_zero_recurrence hn hnc (j := m) (ℓ := ℓ) (by omega)
      have hge : (Nat.card ↥(ω m).1 : ℤ) * D (m + 1) ≤ D m := by
        dsimp only [D]; linarith [Nat.cast_nonneg (α := ℤ)
          (Nat.card ↥(RelativeCrossEdgeSet hn ω m ℓ))]
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range m, (Nat.card ↥(ω j).1 : ℤ) :=
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      calc (∏ j ∈ Finset.range (m + 1), (Nat.card ↥(ω j).1 : ℤ)) * D (m + 1)
          = (∏ j ∈ Finset.range m, (Nat.card ↥(ω j).1 : ℤ)) *
              ((Nat.card ↥(ω m).1 : ℤ) * D (m + 1)) := by rw [Finset.prod_range_succ, mul_assoc]
        _ ≤ (∏ j ∈ Finset.range m, (Nat.card ↥(ω j).1 : ℤ)) * D m :=
              mul_le_mul_of_nonneg_left hge hprod_nn
        _ ≤ D 0 := ih hm_le
  exact hstep (ℓ - 1) le_rfl

/-- Upper bound on `#(RelativeCrossEdgeSet hn ω j ℓ)` (`L2384–2392`): under `SatisfiesNoCorner`,
`Nat.card ↥(RelativeCrossEdgeSet hn ω j ℓ) ≤ (n 0 - 1) * n 1 ^ (ℓ - j) + n 0 ^ (ℓ - j) * (n 1 - 1)`.
-/
theorem natCard_relativeCrossEdgeSet_le {n : Fin 2 → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (hnc : SatisfiesNoCorner hn ω) {j ℓ : ℕ} :
    Nat.card ↥(RelativeCrossEdgeSet hn ω j ℓ) ≤
      (n 0 - 1) * n 1 ^ (ℓ - j) + n 0 ^ (ℓ - j) * (n 1 - 1) := by
  classical
  by_cases hjℓ : j + 1 ≤ ℓ
  · let W := StageWord (fun s ↦ ↥(ω s).1) j ℓ
    let m := ℓ - (j + 1)
    have hpow_pos : ∀ s : Fin 2, 1 ≤ n s ^ m := fun s ↦
      Nat.one_le_pow m (n s) (by have := hn s; omega)
    -- Every cross edge `e` decomposes into an ordered pair `(u, v)` (`e.1 = {u, v}`) along axis `r`
    have edge_info : ∀ e : ↥(RelativeCrossEdgeSet hn ω j ℓ),
        ∃ (r : Fin 2) (u v : W),
          e.1 = {u, v} ∧
          subWordCoordIndex r u / n r ^ m < n r - 1 ∧
          subWordCoordIndex r u =
            n r ^ m * (subWordCoordIndex r u / n r ^ m) + (n r ^ m - 1) ∧
          subWordCoordIndex r v = subWordCoordIndex r u + 1 ∧
          ∀ s : Fin 2, s ≠ r → subWordCoordIndex s v = subWordCoordIndex s u := fun e ↦ by
      obtain ⟨a, b, hab_ne, he_ab⟩ := Finset.card_eq_two.mp e.2.2.1
      have hab : a ≠ b ∧ e.1 = {a, b} := ⟨hab_ne, he_ab⟩
      have heN : ({a, b} : Finset W) ∈ (fractalCubeNIFS hn ω).nerveComplex j ℓ := hab.2 ▸ e.2.1
      obtain ⟨_, i₀, i'₀, v₀, v'₀, hi₀_ne, _, he_xi⟩ := e.2.2.2
      change e.1 = {xiVertex (Nat.le_succ j) hjℓ i₀ v₀,
        xiVertex (Nat.le_succ j) hjℓ i'₀ v'₀} at he_xi
      have hsplit_ne : splitFst (Nat.le_succ j) hjℓ a ≠ splitFst (Nat.le_succ j) hjℓ b := by
        intro hEq
        have h1 : xiVertex (Nat.le_succ j) hjℓ i₀ v₀ ∈ ({a, b} : Finset W) := by
          rw [← hab.2, he_xi]; exact Finset.mem_insert_self _ _
        have h2 : xiVertex (Nat.le_succ j) hjℓ i'₀ v'₀ ∈ ({a, b} : Finset W) := by
          rw [← hab.2, he_xi]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hs1 : i₀ = splitFst (Nat.le_succ j) hjℓ a := by
          rcases Finset.mem_insert.mp h1 with h | h
          · simpa [splitFst_xiVertex] using congrArg (splitFst (Nat.le_succ j) hjℓ) h
          · rw [hEq, ← Finset.mem_singleton.mp h, splitFst_xiVertex]
        have hs2 : i'₀ = splitFst (Nat.le_succ j) hjℓ a := by
          rcases Finset.mem_insert.mp h2 with h | h
          · simpa [splitFst_xiVertex] using congrArg (splitFst (Nat.le_succ j) hjℓ) h
          · rw [hEq, ← Finset.mem_singleton.mp h, splitFst_xiVertex]
        exact hi₀_ne (hs1.trans hs2.symm)
      let ia := (stageWordOneEquiv (fun s ↦ ↥(ω s).1) j (splitFst (Nat.le_succ j) hjℓ a)).1
      let ib := (stageWordOneEquiv (fun s ↦ ↥(ω s).1) j (splitFst (Nat.le_succ j) hjℓ b)).1
      let va := splitSnd (Nat.le_succ j) hjℓ a
      let vb := splitSnd (Nat.le_succ j) hjℓ b
      have hdecomp_a : ∀ s : Fin 2,
          subWordCoordIndex s a = n s ^ m * (ia s : ℕ) + subWordCoordIndex s va := fun s ↦ by
        conv_lhs => rw [← xiVertex_splitFst_splitSnd (Nat.le_succ j) hjℓ a]
        rw [subWordCoordIndex_xiVertex hn s (Nat.le_succ j) hjℓ]
        have ha1 : splitFst (Nat.le_succ j) hjℓ a =
            stageWordSingle (I := fun q ↦ ↥(ω q).1) j
              (stageWordOneEquiv (fun q ↦ ↥(ω q).1) j (splitFst (Nat.le_succ j) hjℓ a)) :=
          ((stageWordOneEquiv (fun q ↦ ↥(ω q).1) j).symm_apply_apply _).symm.trans
            (stageWordOneEquiv_symm_apply (I := fun q ↦ ↥(ω q).1) j _)
        conv_lhs => rw [ha1, subWordCoordIndex_stageWordSingle hn]
      have hdecomp_b : ∀ s : Fin 2,
          subWordCoordIndex s b = n s ^ m * (ib s : ℕ) + subWordCoordIndex s vb := fun s ↦ by
        conv_lhs => rw [← xiVertex_splitFst_splitSnd (Nat.le_succ j) hjℓ b]
        rw [subWordCoordIndex_xiVertex hn s (Nat.le_succ j) hjℓ]
        have hb1 : splitFst (Nat.le_succ j) hjℓ b =
            stageWordSingle (I := fun q ↦ ↥(ω q).1) j
              (stageWordOneEquiv (fun q ↦ ↥(ω q).1) j (splitFst (Nat.le_succ j) hjℓ b)) :=
          ((stageWordOneEquiv (fun q ↦ ↥(ω q).1) j).symm_apply_apply _).symm.trans
            (stageWordOneEquiv_symm_apply (I := fun q ↦ ↥(ω q).1) j _)
        conv_lhs => rw [hb1, subWordCoordIndex_stageWordSingle hn]
      have hinter := (fractalCubeNIFS hn ω).pair_mem_nerveComplex_iff.mp heN
      obtain ⟨r, hstep, heq_other⟩ :=
        subWordAdjacent_of_nonempty_inter_stagePiece hn hnc hab.1 hinter
      have hlt_a : subWordCoordIndex r va < n r ^ m := subWordCoordIndex_lt hn r va
      have hlt_b : subWordCoordIndex r vb < n r ^ m := subWordCoordIndex_lt hn r vb
      have hp := hpow_pos r
      have hia_lt : (ia r : ℕ) < n r := (ia r).2
      have hib_lt : (ib r : ℕ) < n r := (ib r).2
      have hia_ne_ib : (ia r : ℕ) ≠ (ib r : ℕ) := fun hr_eq ↦ by
        have hia_eq_ib : ia = ib := funext fun s ↦ by
          by_cases hsr : s = r
          · subst s; exact Fin.ext hr_eq
          · have heq := heq_other s hsr
            rw [hdecomp_a s, hdecomp_b s] at heq
            have hdiv := congrArg (· / n s ^ m) heq
            rw [Nat.mul_add_div (hpow_pos s), Nat.mul_add_div (hpow_pos s),
              Nat.div_eq_zero_iff.mpr (Or.inr (subWordCoordIndex_lt hn s va)),
              Nat.div_eq_zero_iff.mpr (Or.inr (subWordCoordIndex_lt hn s vb)),
              add_zero, add_zero] at hdiv
            exact Fin.ext hdiv
        exact hsplit_ne ((stageWordOneEquiv (fun q ↦ ↥(ω q).1) j).injective
          (Subtype.ext hia_eq_ib))
      rcases hstep with hs1 | hs2
      · have hstep_i : (ia r : ℕ) + 1 = (ib r : ℕ) := by
          rw [hdecomp_a r, hdecomp_b r] at hs1
          by_contra hne1
          rcases lt_or_gt_of_ne hia_ne_ib with hlt_i | hgt_i
          · have h2 : (ia r : ℕ) + 2 ≤ (ib r : ℕ) := by omega
            have := Nat.mul_le_mul_left (n r ^ m) h2; nlinarith
          · have h1 : (ib r : ℕ) + 1 ≤ (ia r : ℕ) := by omega
            have := Nat.mul_le_mul_left (n r ^ m) h1; nlinarith
        have hva_eq : subWordCoordIndex r va = n r ^ m - 1 := by
          rw [hdecomp_a r, hdecomp_b r, ← hstep_i, Nat.mul_succ] at hs1; omega
        have ha_idx : subWordCoordIndex r a = n r ^ m * (ia r : ℕ) + (n r ^ m - 1) := by
          rw [hdecomp_a r, hva_eq]
        have hdiv_a : subWordCoordIndex r a / n r ^ m = (ia r : ℕ) := by
          rw [ha_idx, Nat.mul_add_div hp, Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), add_zero]
        exact ⟨r, a, b, hab.2, by rw [hdiv_a]; omega, by rw [hdiv_a, ha_idx], hs1.symm,
          fun s hs ↦ (heq_other s hs).symm⟩
      · have hstep_i : (ib r : ℕ) + 1 = (ia r : ℕ) := by
          rw [hdecomp_a r, hdecomp_b r] at hs2
          by_contra hne1
          rcases lt_or_gt_of_ne hia_ne_ib.symm with hlt_i | hgt_i
          · have h2 : (ib r : ℕ) + 2 ≤ (ia r : ℕ) := by omega
            have := Nat.mul_le_mul_left (n r ^ m) h2; nlinarith
          · have h1 : (ia r : ℕ) + 1 ≤ (ib r : ℕ) := by omega
            have := Nat.mul_le_mul_left (n r ^ m) h1; nlinarith
        have hvb_eq : subWordCoordIndex r vb = n r ^ m - 1 := by
          rw [hdecomp_a r, hdecomp_b r, ← hstep_i, Nat.mul_succ] at hs2; omega
        have hb_idx : subWordCoordIndex r b = n r ^ m * (ib r : ℕ) + (n r ^ m - 1) := by
          rw [hdecomp_b r, hvb_eq]
        have hdiv_b : subWordCoordIndex r b / n r ^ m = (ib r : ℕ) := by
          rw [hb_idx, Nat.mul_add_div hp, Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), add_zero]
        exact ⟨r, b, a, by rw [hab.2, Finset.pair_comm], by rw [hdiv_b]; omega,
          by rw [hdiv_b, hb_idx], hs2.symm, fun s hs ↦ heq_other s hs⟩
    let Cod := (Fin (n 0 - 1) × Fin (n 1 ^ (ℓ - j))) ⊕ (Fin (n 0 ^ (ℓ - j)) × Fin (n 1 - 1))
    let encode : ↥(RelativeCrossEdgeSet hn ω j ℓ) → Cod := fun e ↦
      let r := Classical.choose (edge_info e)
      let u := Classical.choose (Classical.choose_spec (edge_info e))
      let hr := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (edge_info e)))
      if h0 : r = 0 then
        Sum.inl (⟨subWordCoordIndex 0 u / n 0 ^ m, h0 ▸ hr.2.1⟩,
          ⟨subWordCoordIndex 1 u, subWordCoordIndex_lt hn 1 u⟩)
      else
        have hr1 : r = 1 := by
          rcases fin2_eq_zero_or_one r with hr0 | hr1
          · exact (h0 hr0).elim
          · exact hr1
        Sum.inr (⟨subWordCoordIndex 0 u, subWordCoordIndex_lt hn 0 u⟩,
          ⟨subWordCoordIndex 1 u / n 1 ^ m, hr1 ▸ hr.2.1⟩)
    have hencode_inj : Function.Injective encode := by
      intro e₁ e₂ heq
      let r₁ := Classical.choose (edge_info e₁)
      let u₁ := Classical.choose (Classical.choose_spec (edge_info e₁))
      let v₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec (edge_info e₁)))
      have hr₁ : e₁.1 = {u₁, v₁} ∧
          subWordCoordIndex r₁ u₁ / n r₁ ^ m < n r₁ - 1 ∧
          subWordCoordIndex r₁ u₁ =
            n r₁ ^ m * (subWordCoordIndex r₁ u₁ / n r₁ ^ m) + (n r₁ ^ m - 1) ∧
          subWordCoordIndex r₁ v₁ = subWordCoordIndex r₁ u₁ + 1 ∧
          ∀ s : Fin 2, s ≠ r₁ → subWordCoordIndex s v₁ = subWordCoordIndex s u₁ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (edge_info e₁)))
      let r₂ := Classical.choose (edge_info e₂)
      let u₂ := Classical.choose (Classical.choose_spec (edge_info e₂))
      let v₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec (edge_info e₂)))
      have hr₂ : e₂.1 = {u₂, v₂} ∧
          subWordCoordIndex r₂ u₂ / n r₂ ^ m < n r₂ - 1 ∧
          subWordCoordIndex r₂ u₂ =
            n r₂ ^ m * (subWordCoordIndex r₂ u₂ / n r₂ ^ m) + (n r₂ ^ m - 1) ∧
          subWordCoordIndex r₂ v₂ = subWordCoordIndex r₂ u₂ + 1 ∧
          ∀ s : Fin 2, s ≠ r₂ → subWordCoordIndex s v₂ = subWordCoordIndex s u₂ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (edge_info e₂)))
      apply Subtype.ext; rw [hr₁.1, hr₂.1]
      by_cases h1 : r₁ = 0 <;> by_cases h2 : r₂ = 0
      · have he1 : encode e₁ = Sum.inl (⟨subWordCoordIndex 0 u₁ / n 0 ^ m, h1 ▸ hr₁.2.1⟩,
            ⟨subWordCoordIndex 1 u₁, subWordCoordIndex_lt hn 1 u₁⟩) :=
          dite_eq_left_of_eq_true (eq_true h1)
        have he2 : encode e₂ = Sum.inl (⟨subWordCoordIndex 0 u₂ / n 0 ^ m, h2 ▸ hr₂.2.1⟩,
            ⟨subWordCoordIndex 1 u₂, subWordCoordIndex_lt hn 1 u₂⟩) :=
          dite_eq_left_of_eq_true (eq_true h2)
        rw [he1, he2, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff] at heq
        dsimp only at heq
        have h1_idx := hr₁.2.2.1; have h2_idx := hr₂.2.2.1
        have h1_step := hr₁.2.2.2.1; have h2_step := hr₂.2.2.2.1
        have h1_oth := hr₁.2.2.2.2; have h2_oth := hr₂.2.2.2.2
        rw [h1] at h1_idx h1_step h1_oth; rw [h2] at h2_idx h2_step h2_oth
        have hu0 : subWordCoordIndex 0 u₁ = subWordCoordIndex 0 u₂ := by
          rw [h1_idx, h2_idx, heq.1]
        have hu : u₁ = u₂ := eq_of_forall_subWordCoordIndex_eq hn fun s ↦ by
          rcases fin2_eq_zero_or_one s with rfl | rfl
          · exact hu0
          · exact heq.2
        have hv : v₁ = v₂ := eq_of_forall_subWordCoordIndex_eq hn fun s ↦ by
          rcases fin2_eq_zero_or_one s with rfl | rfl
          · rw [h1_step, h2_step, hu0]
          · rw [h1_oth 1 (by decide), h2_oth 1 (by decide), heq.2]
        rw [hu, hv]
      · have he1 : encode e₁ = _ := dite_eq_left_of_eq_true (eq_true h1)
        have he2 : encode e₂ = _ := dite_eq_right_of_eq_false (eq_false h2)
        rw [he1, he2] at heq; nomatch heq
      · have he1 : encode e₁ = _ := dite_eq_right_of_eq_false (eq_false h1)
        have he2 : encode e₂ = _ := dite_eq_left_of_eq_true (eq_true h2)
        rw [he1, he2] at heq; nomatch heq
      · have hr₁1 : r₁ = 1 := by
          rcases fin2_eq_zero_or_one r₁ with hr0 | hr1
          · exact (h1 hr0).elim
          · exact hr1
        have hr₂1 : r₂ = 1 := by
          rcases fin2_eq_zero_or_one r₂ with hr0 | hr1
          · exact (h2 hr0).elim
          · exact hr1
        have he1 : encode e₁ = Sum.inr (⟨subWordCoordIndex 0 u₁, subWordCoordIndex_lt hn 0 u₁⟩,
            ⟨subWordCoordIndex 1 u₁ / n 1 ^ m, hr₁1 ▸ hr₁.2.1⟩) :=
          dite_eq_right_of_eq_false (eq_false h1)
        have he2 : encode e₂ = Sum.inr (⟨subWordCoordIndex 0 u₂, subWordCoordIndex_lt hn 0 u₂⟩,
            ⟨subWordCoordIndex 1 u₂ / n 1 ^ m, hr₂1 ▸ hr₂.2.1⟩) :=
          dite_eq_right_of_eq_false (eq_false h2)
        rw [he1, he2, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff] at heq
        dsimp only at heq
        have h1_idx := hr₁.2.2.1; have h2_idx := hr₂.2.2.1
        have h1_step := hr₁.2.2.2.1; have h2_step := hr₂.2.2.2.1
        have h1_oth := hr₁.2.2.2.2; have h2_oth := hr₂.2.2.2.2
        rw [hr₁1] at h1_idx h1_step h1_oth; rw [hr₂1] at h2_idx h2_step h2_oth
        have hu1 : subWordCoordIndex 1 u₁ = subWordCoordIndex 1 u₂ := by
          rw [h1_idx, h2_idx, heq.2]
        have hu : u₁ = u₂ := eq_of_forall_subWordCoordIndex_eq hn fun s ↦ by
          rcases fin2_eq_zero_or_one s with rfl | rfl
          · exact heq.1
          · exact hu1
        have hv : v₁ = v₂ := eq_of_forall_subWordCoordIndex_eq hn fun s ↦ by
          rcases fin2_eq_zero_or_one s with rfl | rfl
          · rw [h1_oth 0 (by decide), h2_oth 0 (by decide), heq.1]
          · rw [h1_step, h2_step, hu1]
        rw [hu, hv]
    have hle := Nat.card_le_card_of_injective encode hencode_inj
    have hcard_cod : Nat.card Cod =
        (n 0 - 1) * n 1 ^ (ℓ - j) + n 0 ^ (ℓ - j) * (n 1 - 1) := by
      dsimp only [Cod]
      rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin,
        Nat.card_fin]
    rwa [hcard_cod] at hle
  · have hemp : IsEmpty ↥(RelativeCrossEdgeSet hn ω j ℓ) :=
      ⟨fun e ↦ by
        obtain ⟨hjℓ', _⟩ := e.2.2.2
        exact hjℓ hjℓ'⟩
    have hzero : Nat.card ↥(RelativeCrossEdgeSet hn ω j ℓ) = 0 :=
      Nat.card_eq_zero.mpr (Or.inl hemp)
    rw [hzero]
    exact Nat.zero_le _

/-! ### 2. Lemma 6.21 (`lem:2by2Mjkl`): exact cross-edge count `= 2` for $n_1 = n_2 = 2, r = 1$ -/

/-- **Lemma 6.21 (`lem:2by2Mjkl`, `L2269–2311`)**: when $d = 2$, $n = ![2, 2]$,
`#(I \ I^{(s)}) = 1` for every stage `s`, and `SatisfiesNoCorner hn ω` holds, for every
$0 \le j$ and $j + 1 \le \ell$ (in particular $j + 1 < \ell$),
`Nat.card ↥(RelativeCrossEdgeSet hn ω j ℓ) = 2`. -/
theorem natCard_relativeCrossEdgeSet_two_by_two_codimOne
    (hn : ∀ r : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) r)
    {ω : ℕ → NonemptySubsets (CubeIndex ![2, 2])}
    (hcard : ∀ s : ℕ, ((Set.univ : Set (CubeIndex ![2, 2])) \ (ω s).1).ncard = 1)
    (hnc : SatisfiesNoCorner hn ω) {j ℓ : ℕ} (hjℓ : j + 1 ≤ ℓ) :
    Nat.card ↥(RelativeCrossEdgeSet hn ω j ℓ) = 2 := by
  classical
  let Φ := fractalCubeNIFS hn ω
  have _ : ∀ s : ℕ, Nonempty ↥(ω s).1 := fun s ↦ (ω s).2.to_subtype
  have _ : ∀ s : ℕ, Finite ↥(ω s).1 := fun _ ↦ Set.toFinite _
  have hn_two : ∀ x : Fin 2, (![2, 2] : Fin 2 → ℕ) x = 2 := fun x ↦ by
    rcases fin2_eq_zero_or_one x with rfl | rfl <;> rfl
  -- Step 1: Count 1-simplices of `N_{j, j+1}` (an L-tromino has 3 vertices and 2 edges):
  let E₁ := {f : Finset (StageWord (fun s ↦ ↥(ω s).1) j (j + 1)) |
    f ∈ Φ.nerveComplex j (j + 1) ∧ f.card = 2}
  obtain ⟨del_j, hdel_j⟩ := Set.ncard_eq_one.mp (hcard j)
  have hωj_eq : (ω j).1 = ({del_j} : Set (CubeIndex ![2, 2]))ᶜ := by
    ext x
    have hiff := Set.ext_iff.mp hdel_j x
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff] at hiff
    simp [← hiff]
  have hE₁_card : Nat.card ↥E₁ = 2 := by
    let mk2 (x y : Fin 2) : CubeIndex ![2, 2] := fun | 0 => x | 1 => y
    let flip2 (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0
    have hflip_ne : ∀ x : Fin 2, flip2 x ≠ x := fun x ↦ by
      rcases fin2_eq_zero_or_one x with rfl | rfl <;> decide
    have hflip_step : ∀ x : Fin 2, (flip2 x : ℕ) + 1 = (x : ℕ) ∨ (x : ℕ) + 1 = (flip2 x : ℕ) :=
      fun x ↦ by rcases fin2_eq_zero_or_one x with rfl | rfl <;> decide
    let cIdx : CubeIndex ![2, 2] := mk2 (flip2 (del_j 0)) (flip2 (del_j 1))
    let p0Idx : CubeIndex ![2, 2] := mk2 (flip2 (del_j 0)) (del_j 1)
    let p1Idx : CubeIndex ![2, 2] := mk2 (del_j 0) (flip2 (del_j 1))
    have hc_mem : cIdx ∈ (ω j).1 := by
      rw [hωj_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; exact hflip_ne (del_j 0) (congrFun h 0)
    have hp0_mem : p0Idx ∈ (ω j).1 := by
      rw [hωj_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; exact hflip_ne (del_j 0) (congrFun h 0)
    have hp1_mem : p1Idx ∈ (ω j).1 := by
      rw [hωj_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; exact hflip_ne (del_j 1) (congrFun h 1)
    let wc := stageWordSingle (I := fun s ↦ ↥(ω s).1) j ⟨cIdx, hc_mem⟩
    let wp0 := stageWordSingle (I := fun s ↦ ↥(ω s).1) j ⟨p0Idx, hp0_mem⟩
    let wp1 := stageWordSingle (I := fun s ↦ ↥(ω s).1) j ⟨p1Idx, hp1_mem⟩
    have hsing_inj :
        Function.Injective (stageWordSingle (I := fun s ↦ ↥(ω s).1) j) := fun a b h ↦ by
      have h2 := congrArg (stageWordOneEquiv (fun s ↦ ↥(ω s).1) j) h
      rwa [← stageWordOneEquiv_symm_apply, ← stageWordOneEquiv_symm_apply,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    have hcp0_ne : wc ≠ wp0 := fun h ↦
      hflip_ne (del_j 1) (congrFun (congrArg Subtype.val (hsing_inj h)) 1)
    have hcp1_ne : wc ≠ wp1 := fun h ↦
      hflip_ne (del_j 0) (congrFun (congrArg Subtype.val (hsing_inj h)) 0)
    have hp0p1_ne : wp0 ≠ wp1 := fun h ↦
      hflip_ne (del_j 0) (congrFun (congrArg Subtype.val (hsing_inj h)) 0)
    have hadj0 : CubeAdjacent cIdx p0Idx :=
      ⟨1, hflip_step (del_j 1),
        fun s hs ↦ by
          rcases fin2_eq_zero_or_one s with rfl | rfl
          · rfl
          · exact (hs rfl).elim⟩
    have hadj1 : CubeAdjacent cIdx p1Idx :=
      ⟨0, hflip_step (del_j 0),
        fun s hs ↦ by
          rcases fin2_eq_zero_or_one s with rfl | rfl
          · exact (hs rfl).elim
          · rfl⟩
    have he0_mem : ({wc, wp0} : Finset _) ∈ E₁ :=
      ⟨(Φ.pair_mem_nerveComplex_iff).mpr <| by
        rw [Φ.stagePiece_def, Φ.stagePiece_def, Φ.stageMap_stageWordSingle,
          Φ.stageMap_stageWordSingle]
        exact nonempty_inter_stagePiece_of_cubeAdjacent hn
          (fun s ↦ by rw [hcard s]; norm_num) j hadj0,
       Finset.card_pair hcp0_ne⟩
    have he1_mem : ({wc, wp1} : Finset _) ∈ E₁ :=
      ⟨(Φ.pair_mem_nerveComplex_iff).mpr <| by
        rw [Φ.stagePiece_def, Φ.stagePiece_def, Φ.stageMap_stageWordSingle,
          Φ.stageMap_stageWordSingle]
        exact nonempty_inter_stagePiece_of_cubeAdjacent hn
          (fun s ↦ by rw [hcard s]; norm_num) j hadj1,
       Finset.card_pair hcp1_ne⟩
    have he_ne : ({wc, wp0} : Finset _) ≠ {wc, wp1} := fun h ↦ by
      have hm : wp0 ∈ ({wc, wp1} : Finset _) := h ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hcp0_ne h1.symm
      · exact hp0p1_ne (Finset.mem_singleton.mp h2)
    have hE₁_eq : E₁ = {({wc, wp0} : Finset _), {wc, wp1}} := by
      ext f
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hfN, hf2⟩ ↦ ?_, ?_⟩
      · obtain ⟨wa, wb, hwab_ne, rfl⟩ := Finset.card_eq_two.mp hf2
        have htri : ∀ w : StageWord (fun s ↦ ↥(ω s).1) j (j + 1),
            w = wc ∨ w = wp0 ∨ w = wp1 := fun w ↦ by
          let u := stageWordOneEquiv (fun s ↦ ↥(ω s).1) j w
          have hw_u : w = stageWordSingle (I := fun s ↦ ↥(ω s).1) j u :=
            ((stageWordOneEquiv (fun s ↦ ↥(ω s).1) j).symm_apply_apply w).symm.trans
              (stageWordOneEquiv_symm_apply (I := fun s ↦ ↥(ω s).1) j u)
          let uVal : CubeIndex ![2, 2] := u.1
          have hu_ne : uVal ≠ del_j := by
            have hm : uVal ∈ (ω j).1 := u.2
            rwa [hωj_eq, Set.mem_compl_iff, Set.mem_singleton_iff] at hm
          have hbin : ∀ x y : Fin 2, x = y ∨ x = flip2 y := fun x y ↦ by
            rcases fin2_eq_zero_or_one x with rfl | rfl <;>
              rcases fin2_eq_zero_or_one y with rfl | rfl <;> decide
          rcases hbin (uVal 0) (del_j 0) with h0 | h0 <;>
            rcases hbin (uVal 1) (del_j 1) with h1 | h1
          · exfalso; refine hu_ne (funext fun s ↦ ?_)
            rcases fin2_eq_zero_or_one s with rfl | rfl <;> assumption
          · right; right; rw [hw_u]; congr 1; apply Subtype.ext; funext s
            rcases fin2_eq_zero_or_one s with rfl | rfl
            · exact h0
            · exact h1
          · right; left; rw [hw_u]; congr 1; apply Subtype.ext; funext s
            rcases fin2_eq_zero_or_one s with rfl | rfl
            · exact h0
            · exact h1
          · left; rw [hw_u]; congr 1; apply Subtype.ext; funext s
            rcases fin2_eq_zero_or_one s with rfl | rfl
            · exact h0
            · exact h1
        have hnot_p0p1 : ({wp0, wp1} : Finset _) ∉ Φ.nerveComplex j (j + 1) := fun hm ↦ by
          obtain ⟨r, _, hother⟩ := subWordAdjacent_of_nonempty_inter_stagePiece hn hnc hp0p1_ne
            (Φ.pair_mem_nerveComplex_iff.mp hm)
          rcases fin2_eq_zero_or_one r with rfl | rfl
          · have ho := hother 1 (by decide)
            simp only [wp0, wp1, subWordCoordIndex_stageWordSingle hn] at ho
            exact hflip_ne (del_j 1) (Fin.ext ho.symm)
          · have ho := hother 0 (by decide)
            simp only [wp0, wp1, subWordCoordIndex_stageWordSingle hn] at ho
            exact hflip_ne (del_j 0) (Fin.ext ho)
        rcases htri wa with rfl | rfl | rfl <;> rcases htri wb with rfl | rfl | rfl
        · exact (hwab_ne rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl (Finset.pair_comm wp0 wc)
        · exact (hwab_ne rfl).elim
        · exact (hnot_p0p1 hfN).elim
        · exact Or.inr (Finset.pair_comm wp1 wc)
        · exact (hnot_p0p1 (Finset.pair_comm wp1 wp0 ▸ hfN)).elim
        · exact (hwab_ne rfl).elim
      · rintro (rfl | rfl)
        · exact he0_mem
        · exact he1_mem
    rw [Nat.card_coe_set_eq, hE₁_eq, Set.ncard_pair he_ne]
  -- Step 2: Show `e ↦ e.image (splitFst (Nat.le_succ j) hjℓ)` is a bijection
  -- `RelativeCrossEdgeSet hn ω j ℓ ≃ E₁`:
  -- Helper: unique extension property by induction on `m = ℓ - (j + 1)`:
  have hunique_lift : ∀ (m : ℕ) {i i' : StageWord (fun s ↦ ↥(ω s).1) j (j + 1)},
      i ≠ i' →
      ∀ {v₁ v'₁ v₂ v'₂ : StageWord (fun s ↦ ↥(ω s).1) (j + 1) (j + 1 + m)},
        ({xiVertex (Nat.le_succ j) (Nat.le_add_right _ m) i v₁,
          xiVertex (Nat.le_succ j) (Nat.le_add_right _ m) i' v'₁} : Finset _) ∈
            Φ.nerveComplex j (j + 1 + m) →
        ({xiVertex (Nat.le_succ j) (Nat.le_add_right _ m) i v₂,
          xiVertex (Nat.le_succ j) (Nat.le_add_right _ m) i' v'₂} : Finset _) ∈
            Φ.nerveComplex j (j + 1 + m) →
        v₁ = v₂ ∧ v'₁ = v'₂ := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ _ _ _; exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    | succ m ih =>
      intro i i' hi_ne v₁ v'₁ v₂ v'₂ hm1 hm2
      let hle_m : j + 1 ≤ j + 1 + m := Nat.le_add_right _ m
      let hle_s : j + 1 ≤ j + 1 + (m + 1) := Nat.le_add_right _ (m + 1)
      have hphi_xi : ∀ (u : StageWord (fun s ↦ ↥(ω s).1) j (j + 1))
          (v : StageWord (fun s ↦ ↥(ω s).1) (j + 1) (j + 1 + (m + 1))),
          Φ.nerveProj (j := j) (k := j + 1 + m) (by omega) (xiVertex (Nat.le_succ j) hle_s u v) =
            xiVertex (Nat.le_succ j) hle_m u (phiVertex hle_m v) := by
        intro u v
        rw [Φ.nerveProj_apply]
        refine eq_of_forall_subWordCoordIndex_eq hn fun s ↦ ?_
        have h1 : subWordCoordIndex s (xiVertex (Nat.le_succ j) hle_s u v) =
            (![2, 2] : Fin 2 → ℕ) s * subWordCoordIndex s
              (phiVertex (by omega : j ≤ j + 1 + m) (xiVertex (Nat.le_succ j) hle_s u v)) +
            ((lastCoord (by omega : j ≤ j + 1 + m)
              (xiVertex (Nat.le_succ j) hle_s u v)).1 s : ℕ) := by
          conv_lhs =>
            rw [← stageWordSnoc_phiVertex_lastCoord (by omega : j ≤ j + 1 + m)
              (xiVertex (Nat.le_succ j) hle_s u v), subWordCoordIndex_stageWordSnoc hn]
        have h2 : subWordCoordIndex s (xiVertex (Nat.le_succ j) hle_s u v) =
            (![2, 2] : Fin 2 → ℕ) s * ((![2, 2] : Fin 2 → ℕ) s ^ m * subWordCoordIndex s u +
              subWordCoordIndex s (phiVertex hle_m v)) +
            ((lastCoord hle_m v).1 s : ℕ) := by
          rw [subWordCoordIndex_xiVertex hn s (Nat.le_succ j) hle_s u v]
          conv_lhs =>
            rw [← stageWordSnoc_phiVertex_lastCoord hle_m v, subWordCoordIndex_stageWordSnoc hn]
          have hpow : (![2, 2] : Fin 2 → ℕ) s ^ (j + 1 + (m + 1) - (j + 1)) =
              (![2, 2] : Fin 2 → ℕ) s * (![2, 2] : Fin 2 → ℕ) s ^ m := by
            have : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
            rw [this, pow_succ']
          rw [hpow]; ring
        have h3 : subWordCoordIndex s (xiVertex (Nat.le_succ j) hle_m u (phiVertex hle_m v)) =
            (![2, 2] : Fin 2 → ℕ) s ^ m * subWordCoordIndex s u +
              subWordCoordIndex s (phiVertex hle_m v) := by
          rw [subWordCoordIndex_xiVertex hn s (Nat.le_succ j) hle_m]
          have : j + 1 + m - (j + 1) = m := by omega
          rw [this]
        have hl1 := ((lastCoord (by omega : j ≤ j + 1 + m)
          (xiVertex (Nat.le_succ j) hle_s u v)).1 s).2
        have hl2 := ((lastCoord hle_m v).1 s).2
        have hns : 2 ≤ (![2, 2] : Fin 2 → ℕ) s := hn s
        rw [h3]
        have hdiv := congrArg (· / (![2, 2] : Fin 2 → ℕ) s) (h1.symm.trans h2)
        rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
          Nat.div_eq_zero_iff.mpr (Or.inr hl1), Nat.div_eq_zero_iff.mpr (Or.inr hl2)] at hdiv
        omega
      have hproj_mem : ∀ {a b : StageWord (fun s ↦ ↥(ω s).1) (j + 1) (j + 1 + (m + 1))},
          ({xiVertex (Nat.le_succ j) hle_s i a, xiVertex (Nat.le_succ j) hle_s i' b} : Finset _) ∈
            Φ.nerveComplex j (j + 1 + (m + 1)) →
          ({xiVertex (Nat.le_succ j) hle_m i (phiVertex hle_m a),
            xiVertex (Nat.le_succ j) hle_m i' (phiVertex hle_m b)} : Finset _) ∈
            Φ.nerveComplex j (j + 1 + m) := by
        intro a b hm_ab
        rw [Φ.pair_mem_nerveComplex_iff] at hm_ab ⊢
        rcases hm_ab with ⟨z, hza, hzb⟩
        have h1 := Φ.stagePiece_subset_phiVertex (by omega : j ≤ j + 1 + m)
          (xiVertex (Nat.le_succ j) hle_s i a) hza
        have h2 := Φ.stagePiece_subset_phiVertex (by omega : j ≤ j + 1 + m)
          (xiVertex (Nat.le_succ j) hle_s i' b) hzb
        have hp1 := hphi_xi i a; rw [Φ.nerveProj_apply] at hp1
        have hp2 := hphi_xi i' b; rw [Φ.nerveProj_apply] at hp2
        exact ⟨z, hp1 ▸ h1, hp2 ▸ h2⟩
      obtain ⟨hphi_v, hphi_v'⟩ := ih hi_ne (hproj_mem hm1) (hproj_mem hm2)
      let q := j + 1 + m
      let d₁ := lastCoord hle_m v₁; let d'₁ := lastCoord hle_m v'₁
      let d₂ := lastCoord hle_m v₂; let d'₂ := lastCoord hle_m v'₂
      have hv_idx : ∀ (s : Fin 2) (v : StageWord (fun r ↦ ↥(ω r).1) (j + 1) (j + 1 + (m + 1))),
          subWordCoordIndex s v = 2 * subWordCoordIndex s (phiVertex hle_m v) +
            ((lastCoord hle_m v).1 s : ℕ) := fun s v ↦ by
        conv_lhs =>
          rw [← stageWordSnoc_phiVertex_lastCoord hle_m v, subWordCoordIndex_stageWordSnoc hn]
        congr 2
        exact hn_two s
      have hw1_ne : xiVertex (Nat.le_succ j) hle_s i v₁ ≠ xiVertex (Nat.le_succ j) hle_s i' v'₁ :=
        fun h ↦ hi_ne (by
          have hs := congrArg (splitFst (Nat.le_succ j) hle_s) h
          rwa [splitFst_xiVertex, splitFst_xiVertex] at hs)
      have hw2_ne : xiVertex (Nat.le_succ j) hle_s i v₂ ≠ xiVertex (Nat.le_succ j) hle_s i' v'₂ :=
        fun h ↦ hi_ne (by
          have hs := congrArg (splitFst (Nat.le_succ j) hle_s) h
          rwa [splitFst_xiVertex, splitFst_xiVertex] at hs)
      obtain ⟨r1, hstep1, hother1⟩ :=
        subWordAdjacent_of_nonempty_inter_stagePiece hn hnc hw1_ne
          (Φ.pair_mem_nerveComplex_iff.mp hm1)
      obtain ⟨r2, hstep2, hother2⟩ :=
        subWordAdjacent_of_nonempty_inter_stagePiece hn hnc hw2_ne
          (Φ.pair_mem_nerveComplex_iff.mp hm2)
      have hexpand : ∀ (s : Fin 2) (u : StageWord (fun q ↦ ↥(ω q).1) j (j + 1))
          (v : StageWord (fun q ↦ ↥(ω q).1) (j + 1) (j + 1 + (m + 1))),
          subWordCoordIndex s (xiVertex (Nat.le_succ j) hle_s u v) =
            2 ^ (m + 1) * subWordCoordIndex s u + subWordCoordIndex s v := fun s u v ↦ by
        rw [subWordCoordIndex_xiVertex hn s (Nat.le_succ j) hle_s]
        have hsub : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
        rw [hsub]
        congr 2; congr 1
        exact hn_two s
      have hr_same : r1 = r2 := by
        by_contra hne_r
        have heq_i : subWordCoordIndex r2 i = subWordCoordIndex r2 i' := by
          have ho := hother1 r2 (Ne.symm hne_r)
          rw [hexpand, hexpand] at ho
          have hl1 : subWordCoordIndex r2 v₁ < 2 ^ (m + 1) := by
            have h := subWordCoordIndex_lt hn r2 v₁
            have hsub : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
            rwa [hsub, hn_two r2] at h
          have hl2 : subWordCoordIndex r2 v'₁ < 2 ^ (m + 1) := by
            have h := subWordCoordIndex_lt hn r2 v'₁
            have hsub : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
            rwa [hsub, hn_two r2] at h
          have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by norm_num)
          have hd := congrArg (· / 2 ^ (m + 1)) ho
          rw [Nat.mul_add_div hp, Nat.mul_add_div hp,
            Nat.div_eq_zero_iff.mpr (Or.inr hl1), Nat.div_eq_zero_iff.mpr (Or.inr hl2)] at hd
          omega
        rw [hexpand, hexpand, heq_i] at hstep2
        have hlt_a : subWordCoordIndex r2 v₂ < 2 ^ (m + 1) := by
          have h := subWordCoordIndex_lt hn r2 v₂
          have hsub : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
          rwa [hsub, hn_two r2] at h
        have hlt_b : subWordCoordIndex r2 v'₂ < 2 ^ (m + 1) := by
          have h := subWordCoordIndex_lt hn r2 v'₂
          have hsub : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
          rwa [hsub, hn_two r2] at h
        have ho2 := hother2 r1 hne_r
        rw [hexpand, hexpand] at ho2
        have hl3 : subWordCoordIndex r1 v₂ < 2 ^ (m + 1) := by
          have h := subWordCoordIndex_lt hn r1 v₂
          have hsub : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
          rwa [hsub, hn_two r1] at h
        have hl4 : subWordCoordIndex r1 v'₂ < 2 ^ (m + 1) := by
          have h := subWordCoordIndex_lt hn r1 v'₂
          have hsub : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
          rwa [hsub, hn_two r1] at h
        have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by norm_num)
        have hd := congrArg (· / 2 ^ (m + 1)) ho2
        rw [Nat.mul_add_div hp, Nat.mul_add_div hp,
          Nat.div_eq_zero_iff.mpr (Or.inr hl3), Nat.div_eq_zero_iff.mpr (Or.inr hl4)] at hd
        exact hi_ne (eq_of_forall_subWordCoordIndex_eq hn fun s ↦ by
          by_cases hsr : s = r1
          · subst s; omega
          · have hs2 : s = r2 := by
              rcases fin2_eq_zero_or_one s with rfl | rfl <;>
                rcases fin2_eq_zero_or_one r1 with rfl | rfl <;>
                rcases fin2_eq_zero_or_one r2 with rfl | rfl <;>
                first | rfl | contradiction
            subst s; exact heq_i)
      subst r2
      let s_other : Fin 2 := if r1 = 0 then 1 else 0
      have hs_ne : s_other ≠ r1 := by
        rcases fin2_eq_zero_or_one r1 with rfl | rfl <;> decide
      have heq_other_i : subWordCoordIndex s_other i = subWordCoordIndex s_other i' := by
        have ho := hother1 s_other hs_ne
        rw [hexpand, hexpand] at ho
        have hl1 : subWordCoordIndex s_other v₁ < 2 ^ (m + 1) := by
          have h := subWordCoordIndex_lt hn s_other v₁
          have hsub : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
          rwa [hsub, hn_two s_other] at h
        have hl2 : subWordCoordIndex s_other v'₁ < 2 ^ (m + 1) := by
          have h := subWordCoordIndex_lt hn s_other v'₁
          have hsub : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
          rwa [hsub, hn_two s_other] at h
        have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by norm_num)
        have hd := congrArg (· / 2 ^ (m + 1)) ho
        rw [Nat.mul_add_div hp, Nat.mul_add_div hp,
          Nat.div_eq_zero_iff.mpr (Or.inr hl1), Nat.div_eq_zero_iff.mpr (Or.inr hl2)] at hd
        omega
      have hne_i_r1 : subWordCoordIndex r1 i ≠ subWordCoordIndex r1 i' := fun h ↦
        hi_ne (eq_of_forall_subWordCoordIndex_eq hn fun s ↦ by
          by_cases hs : s = r1
          · exact hs ▸ h
          · have hso : s = s_other := by
              rcases fin2_eq_zero_or_one s with rfl | rfl <;>
                rcases fin2_eq_zero_or_one r1 with rfl | rfl <;>
                dsimp only [s_other] at * <;> first | rfl | contradiction
            exact hso ▸ heq_other_i)
      have hlast_r1 : d₁.1 r1 = d₂.1 r1 ∧ d'₁.1 r1 = d'₂.1 r1 ∧ d₁.1 r1 ≠ d'₁.1 r1 := by
        have hl_v1 : subWordCoordIndex r1 v₁ < 2 ^ (m + 1) := by
          have h := subWordCoordIndex_lt hn r1 v₁
          have hsub : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
          rwa [hsub, hn_two r1] at h
        have hl_v'1 : subWordCoordIndex r1 v'₁ < 2 ^ (m + 1) := by
          have h := subWordCoordIndex_lt hn r1 v'₁
          have hsub : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
          rwa [hsub, hn_two r1] at h
        have hl_v2 : subWordCoordIndex r1 v₂ < 2 ^ (m + 1) := by
          have h := subWordCoordIndex_lt hn r1 v₂
          have hsub : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
          rwa [hsub, hn_two r1] at h
        have hl_v'2 : subWordCoordIndex r1 v'₂ < 2 ^ (m + 1) := by
          have h := subWordCoordIndex_lt hn r1 v'₂
          have hsub : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
          rwa [hsub, hn_two r1] at h
        have hi_lt : subWordCoordIndex r1 i < 2 := by
          have h := subWordCoordIndex_lt hn r1 i
          have hsub : j + 1 - j = 1 := by omega
          rwa [hsub, pow_one, hn_two r1] at h
        have hi'_lt : subWordCoordIndex r1 i' < 2 := by
          have h := subWordCoordIndex_lt hn r1 i'
          have hsub : j + 1 - j = 1 := by omega
          rwa [hsub, pow_one, hn_two r1] at h
        rw [hexpand, hexpand] at hstep1 hstep2
        have hd1_lt : (d₁.1 r1 : ℕ) < 2 := ((d₁.1 r1).2).trans_eq (hn_two r1)
        have hd'1_lt : (d'₁.1 r1 : ℕ) < 2 := ((d'₁.1 r1).2).trans_eq (hn_two r1)
        have hd2_lt : (d₂.1 r1 : ℕ) < 2 := ((d₂.1 r1).2).trans_eq (hn_two r1)
        have hd'2_lt : (d'₂.1 r1 : ℕ) < 2 := ((d'₂.1 r1).2).trans_eq (hn_two r1)
        have hmod1 : subWordCoordIndex r1 v₁ % 2 = (d₁.1 r1 : ℕ) := by
          rw [hv_idx r1 v₁, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hd1_lt
        have hmod'1 : subWordCoordIndex r1 v'₁ % 2 = (d'₁.1 r1 : ℕ) := by
          rw [hv_idx r1 v'₁, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hd'1_lt
        have hmod2 : subWordCoordIndex r1 v₂ % 2 = (d₂.1 r1 : ℕ) := by
          rw [hv_idx r1 v₂, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hd2_lt
        have hmod'2 : subWordCoordIndex r1 v'₂ % 2 = (d'₂.1 r1 : ℕ) := by
          rw [hv_idx r1 v'₂, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hd'2_lt
        have hpow_even : 2 ^ (m + 1) % 2 = 0 := by
          rw [pow_succ']; exact Nat.mul_mod_right 2 (2 ^ m)
        rcases lt_or_gt_of_ne hne_i_r1 with hilt | higt
        · have hi0 : subWordCoordIndex r1 i = 0 := by omega
          have hi1 : subWordCoordIndex r1 i' = 1 := by omega
          rw [hi0, hi1] at hstep1 hstep2
          have hv1_eq :
              subWordCoordIndex r1 v₁ = 2 ^ (m + 1) - 1 ∧ subWordCoordIndex r1 v'₁ = 0 := by
            rcases hstep1 with h | h <;> omega
          have hv2_eq :
              subWordCoordIndex r1 v₂ = 2 ^ (m + 1) - 1 ∧ subWordCoordIndex r1 v'₂ = 0 := by
            rcases hstep2 with h | h <;> omega
          have hm_max : (2 ^ (m + 1) - 1) % 2 = 1 := by
            have hp : 2 ≤ 2 ^ (m + 1) := by
              rw [pow_succ']; have := Nat.one_le_pow m 2 (by norm_num); omega
            omega
          have h_d1 : (d₁.1 r1 : ℕ) = 1 := by rw [← hmod1, hv1_eq.1, hm_max]
          have h_d'1 : (d'₁.1 r1 : ℕ) = 0 := by rw [← hmod'1, hv1_eq.2]
          have h_d2 : (d₂.1 r1 : ℕ) = 1 := by rw [← hmod2, hv2_eq.1, hm_max]
          have h_d'2 : (d'₂.1 r1 : ℕ) = 0 := by rw [← hmod'2, hv2_eq.2]
          exact ⟨Fin.ext (h_d1.trans h_d2.symm), Fin.ext (h_d'1.trans h_d'2.symm),
            fun h ↦ by have := Fin.ext_iff.mp h; omega⟩
        · have hi1 : subWordCoordIndex r1 i = 1 := by omega
          have hi0 : subWordCoordIndex r1 i' = 0 := by omega
          rw [hi1, hi0] at hstep1 hstep2
          have hv1_eq :
              subWordCoordIndex r1 v₁ = 0 ∧ subWordCoordIndex r1 v'₁ = 2 ^ (m + 1) - 1 := by
            rcases hstep1 with h | h <;> omega
          have hv2_eq :
              subWordCoordIndex r1 v₂ = 0 ∧ subWordCoordIndex r1 v'₂ = 2 ^ (m + 1) - 1 := by
            rcases hstep2 with h | h <;> omega
          have hm_max : (2 ^ (m + 1) - 1) % 2 = 1 := by
            have hp : 2 ≤ 2 ^ (m + 1) := by
              rw [pow_succ']; have := Nat.one_le_pow m 2 (by norm_num); omega
            omega
          have h_d1 : (d₁.1 r1 : ℕ) = 0 := by rw [← hmod1, hv1_eq.1]
          have h_d'1 : (d'₁.1 r1 : ℕ) = 1 := by rw [← hmod'1, hv1_eq.2, hm_max]
          have h_d2 : (d₂.1 r1 : ℕ) = 0 := by rw [← hmod2, hv2_eq.1]
          have h_d'2 : (d'₂.1 r1 : ℕ) = 1 := by rw [← hmod'2, hv2_eq.2, hm_max]
          exact ⟨Fin.ext (h_d1.trans h_d2.symm), Fin.ext (h_d'1.trans h_d'2.symm),
            fun h ↦ by have := Fin.ext_iff.mp h; omega⟩
      have hlast_other1 : d₁.1 s_other = d'₁.1 s_other := by
        have ho := hother1 s_other hs_ne
        rw [hexpand, hexpand, heq_other_i, hv_idx s_other v₁, hv_idx s_other v'₁] at ho
        have hd1_lt : ((lastCoord hle_m v₁).1 s_other : ℕ) < 2 :=
          (((lastCoord hle_m v₁).1 s_other).2).trans_eq (hn_two s_other)
        have hd'1_lt : ((lastCoord hle_m v'₁).1 s_other : ℕ) < 2 :=
          (((lastCoord hle_m v'₁).1 s_other).2).trans_eq (hn_two s_other)
        exact Fin.ext (by omega :
          ((lastCoord hle_m v₁).1 s_other : ℕ) = ((lastCoord hle_m v'₁).1 s_other : ℕ))
      have hlast_other2 : d₂.1 s_other = d'₂.1 s_other := by
        have ho := hother2 s_other hs_ne
        rw [hexpand, hexpand, heq_other_i, hv_idx s_other v₂, hv_idx s_other v'₂] at ho
        have hd2_lt : ((lastCoord hle_m v₂).1 s_other : ℕ) < 2 :=
          (((lastCoord hle_m v₂).1 s_other).2).trans_eq (hn_two s_other)
        have hd'2_lt : ((lastCoord hle_m v'₂).1 s_other : ℕ) < 2 :=
          (((lastCoord hle_m v'₂).1 s_other).2).trans_eq (hn_two s_other)
        exact Fin.ext (by omega :
          ((lastCoord hle_m v₂).1 s_other : ℕ) = ((lastCoord hle_m v'₂).1 s_other : ℕ))
      have hd_other_eq : d₁.1 s_other = d₂.1 s_other := by
        by_contra hne_s
        let S4 : Finset (CubeIndex ![2, 2]) := {d₁.1, d'₁.1, d₂.1, d'₂.1}
        have hsub_ω : (S4 : Set (CubeIndex ![2, 2])) ⊆ (ω q).1 := by
          intro x hx
          simp only [S4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact d₁.2
          · exact d'₁.2
          · exact d₂.2
          · exact d'₂.2
        have h12 : d₁.1 ≠ d'₁.1 := fun h ↦ hlast_r1.2.2 (congrFun h r1)
        have h13 : d₁.1 ≠ d₂.1 := fun h ↦ hne_s (congrFun h s_other)
        have h14 : d₁.1 ≠ d'₂.1 := fun h ↦ hne_s ((congrFun h s_other).trans hlast_other2.symm)
        have h23 : d'₁.1 ≠ d₂.1 := fun h ↦ hne_s (hlast_other1.trans (congrFun h s_other))
        have h24 : d'₁.1 ≠ d'₂.1 := fun h ↦
          hne_s (hlast_other1.trans ((congrFun h s_other).trans hlast_other2.symm))
        have h34 : d₂.1 ≠ d'₂.1 := fun h ↦
          hlast_r1.2.2 (hlast_r1.1.trans ((congrFun h r1).trans hlast_r1.2.1.symm))
        have hS4_card : S4.card = 4 := by
          dsimp only [S4]
          rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
            Finset.card_insert_of_notMem (by simp [h23, h24]),
            Finset.card_pair h34]
        have huniv_card : (Finset.univ : Finset (CubeIndex ![2, 2])).card = 4 := by decide
        have hS4_univ : S4 = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
        have hωq_univ : (ω q).1 = Set.univ := Set.eq_univ_of_univ_subset <| by
          rw [← Finset.coe_univ, ← hS4_univ]; exact hsub_ω
        have hc_q := hcard q
        rw [hωq_univ, Set.sdiff_self, Set.ncard_empty] at hc_q
        omega
      have hd₁_eq : lastCoord hle_m v₁ = lastCoord hle_m v₂ := Subtype.ext <| funext fun s ↦ by
        by_cases hs : s = r1
        · exact hs ▸ hlast_r1.1
        · have hso : s = s_other := by
            rcases fin2_eq_zero_or_one s with rfl | rfl <;>
              rcases fin2_eq_zero_or_one r1 with rfl | rfl <;>
              dsimp only [s_other] at * <;> first | rfl | contradiction
          exact hso ▸ hd_other_eq
      have hd'₁_eq : lastCoord hle_m v'₁ = lastCoord hle_m v'₂ := Subtype.ext <| funext fun s ↦ by
        by_cases hs : s = r1
        · exact hs ▸ hlast_r1.2.1
        · have hso : s = s_other := by
            rcases fin2_eq_zero_or_one s with rfl | rfl <;>
              rcases fin2_eq_zero_or_one r1 with rfl | rfl <;>
              dsimp only [s_other] at * <;> first | rfl | contradiction
          change d'₁.1 s = d'₂.1 s
          rw [hso, ← hlast_other1, hd_other_eq, hlast_other2]
      exact ⟨by rw [← stageWordSnoc_phiVertex_lastCoord hle_m v₁,
          ← stageWordSnoc_phiVertex_lastCoord hle_m v₂, hphi_v, hd₁_eq],
        by rw [← stageWordSnoc_phiVertex_lastCoord hle_m v'₁,
          ← stageWordSnoc_phiVertex_lastCoord hle_m v'₂, hphi_v', hd'₁_eq]⟩
  have hunique_lift_ell : ∀ {i i' : StageWord (fun s ↦ ↥(ω s).1) j (j + 1)},
      i ≠ i' →
      ∀ {v₁ v'₁ v₂ v'₂ : StageWord (fun s ↦ ↥(ω s).1) (j + 1) ℓ},
        ({xiVertex (Nat.le_succ j) hjℓ i v₁,
          xiVertex (Nat.le_succ j) hjℓ i' v'₁} : Finset _) ∈ Φ.nerveComplex j ℓ →
        ({xiVertex (Nat.le_succ j) hjℓ i v₂,
          xiVertex (Nat.le_succ j) hjℓ i' v'₂} : Finset _) ∈ Φ.nerveComplex j ℓ →
        v₁ = v₂ ∧ v'₁ = v'₂ := by
    have hℓ_eq : ℓ = j + 1 + (ℓ - (j + 1)) := by omega
    revert hjℓ
    generalize ℓ - (j + 1) = m at hℓ_eq
    subst hℓ_eq
    intro hjℓ i i' hi_ne v₁ v'₁ v₂ v'₂ hm1 hm2
    exact hunique_lift m hi_ne hm1 hm2
  -- Finish bijection `RelativeCrossEdgeSet hn ω j ℓ ≃ E₁`:
  refine (?_ : Nat.card ↥(RelativeCrossEdgeSet hn ω j ℓ) = Nat.card ↥E₁).trans hE₁_card
  refine Nat.card_congr (Equiv.ofBijective
    (fun e : ↥(RelativeCrossEdgeSet hn ω j ℓ) ↦
      ⟨e.1.image (splitFst (Nat.le_succ j) hjℓ), ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨heN, _, _, i, i', v, v', hi_ne, _, he_def⟩ := e.2
    change e.1 = {xiVertex (Nat.le_succ j) hjℓ i v,
      xiVertex (Nat.le_succ j) hjℓ i' v'} at he_def
    have himg : e.1.image (splitFst (Nat.le_succ j) hjℓ) = {i, i'} := by
      rw [he_def, Finset.image_insert, Finset.image_singleton, splitFst_xiVertex, splitFst_xiVertex]
    rw [himg]
    refine ⟨?_, Finset.card_pair hi_ne⟩
    rw [Φ.pair_mem_nerveComplex_iff, Φ.stagePiece_def, Φ.stagePiece_def]
    rw [he_def, Φ.pair_mem_nerveComplex_iff] at heN
    rcases heN with ⟨z, hzv, hzv'⟩
    rw [Φ.stagePiece_xiVertex (Nat.le_succ j) hjℓ] at hzv
    rw [Φ.stagePiece_xiVertex (Nat.le_succ j) hjℓ] at hzv'
    exact ⟨z, Set.image_mono (Φ.stagePiece_subset_shiftedLimitSet hjℓ v) hzv,
      Set.image_mono (Φ.stagePiece_subset_shiftedLimitSet hjℓ v') hzv'⟩
  · intro e₁ e₂ hEq
    have hEq' : e₁.1.image (splitFst (Nat.le_succ j) hjℓ) =
        e₂.1.image (splitFst (Nat.le_succ j) hjℓ) := congrArg Subtype.val hEq
    obtain ⟨he1N, _, _, i₁, i'₁, v₁, v'₁, hi1_ne, _, he1_def⟩ := e₁.2
    obtain ⟨he2N, _, _, i₂, i'₂, v₂, v'₂, _, _, he2_def⟩ := e₂.2
    change e₁.1 = {xiVertex (Nat.le_succ j) hjℓ i₁ v₁,
      xiVertex (Nat.le_succ j) hjℓ i'₁ v'₁} at he1_def
    change e₂.1 = {xiVertex (Nat.le_succ j) hjℓ i₂ v₂,
      xiVertex (Nat.le_succ j) hjℓ i'₂ v'₂} at he2_def
    have himg1 : e₁.1.image (splitFst (Nat.le_succ j) hjℓ) = {i₁, i'₁} := by
      rw [he1_def, Finset.image_insert, Finset.image_singleton,
        splitFst_xiVertex, splitFst_xiVertex]
    have himg2 : e₂.1.image (splitFst (Nat.le_succ j) hjℓ) = {i₂, i'₂} := by
      rw [he2_def, Finset.image_insert, Finset.image_singleton,
        splitFst_xiVertex, splitFst_xiVertex]
    rw [himg1, himg2] at hEq'
    have hcases : (i₂ = i₁ ∧ i'₂ = i'₁) ∨ (i₂ = i'₁ ∧ i'₂ = i₁) := by
      have hm1 : i₂ ∈ ({i₁, i'₁} : Finset _) := hEq' ▸ Finset.mem_insert_self _ _
      have hm2 : i'₂ ∈ ({i₁, i'₁} : Finset _) :=
        hEq' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hm1 with hi2 | h1
      · rcases Finset.mem_insert.mp hm2 with hi'2 | h2
        · exfalso
          rw [hi2, hi'2] at hEq'
          have hc := congrArg Finset.card hEq'
          rw [Finset.card_pair hi1_ne, Finset.pair_eq_singleton, Finset.card_singleton] at hc
          omega
        · exact Or.inl ⟨hi2, Finset.mem_singleton.mp h2⟩
      · have hi2 : i₂ = i'₁ := Finset.mem_singleton.mp h1
        rcases Finset.mem_insert.mp hm2 with hi'2 | h2
        · exact Or.inr ⟨hi2, hi'2⟩
        · exfalso
          have hi'2 : i'₂ = i'₁ := Finset.mem_singleton.mp h2
          rw [hi2, hi'2] at hEq'
          have hc := congrArg Finset.card hEq'
          rw [Finset.card_pair hi1_ne, Finset.pair_eq_singleton, Finset.card_singleton] at hc
          omega
    apply Subtype.ext
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [he1_def] at he1N; rw [he2_def] at he2N
      obtain ⟨hv, hv'⟩ := hunique_lift_ell hi1_ne he1N he2N
      rw [he1_def, he2_def, hv, hv']
    · rw [he1_def] at he1N; rw [he2_def, Finset.pair_comm] at he2N
      obtain ⟨hv, hv'⟩ := hunique_lift_ell hi1_ne he1N he2N
      rw [he1_def, he2_def, hv, hv', Finset.pair_comm]
  · -- Surjectivity by lifting `{i, i'} ∈ E₁` across `ℓ - (j + 1)` steps via `nerveProj`:
    rintro ⟨f, hfN, hf2⟩
    have hsurj_m : ∀ m : ℕ, ∃ e : Finset (StageWord (fun s ↦ ↥(ω s).1) j (j + 1 + m)),
        e ∈ Φ.nerveComplex j (j + 1 + m) ∧ e.card = 2 ∧
        e.image (splitFst (Nat.le_succ j) (Nat.le_add_right _ m)) = f := by
      intro m
      induction m with
      | zero =>
        refine ⟨f, hfN, hf2, ?_⟩
        have hid : splitFst (I := fun s ↦ ↥(ω s).1) (Nat.le_succ j) (Nat.le_refl (j + 1)) = id :=
          funext fun u ↦ by
            have h := xiVertex_splitFst_splitSnd (Nat.le_succ j) (Nat.le_refl (j + 1)) u
            refine eq_of_forall_subWordCoordIndex_eq hn fun r ↦ ?_
            have h1 := subWordCoordIndex_xiVertex hn r (Nat.le_succ j) (Nat.le_refl (j + 1))
              (splitFst (Nat.le_succ j) (Nat.le_refl (j + 1)) u)
              (splitSnd (Nat.le_succ j) (Nat.le_refl (j + 1)) u)
            rw [h, subWordCoordIndex_of_le hn r le_rfl] at h1
            simp at h1; exact h1.symm
        simp [hid]
      | succ m ih =>
        obtain ⟨em, hemN, hem2, hem_img⟩ := ih
        obtain ⟨u₀, u₁, hu_ne, rfl⟩ := Finset.card_eq_two.mp hem2
        obtain ⟨σ', hσ'_mem, -, hσ'_img⟩ := Φ.nerveProj_surjective_simplices
          (j := j) (k := j + 1 + m) (by omega) hemN
        have hu0_in : u₀ ∈ σ'.image (Φ.nerveProj (by omega)) := by
          rw [hσ'_img]; exact Finset.mem_insert_self _ _
        have hu1_in : u₁ ∈ σ'.image (Φ.nerveProj (by omega)) := by
          rw [hσ'_img]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_image.mp hu0_in with ⟨w₀, hw₀_σ, hw₀_p⟩
        rcases Finset.mem_image.mp hu1_in with ⟨w₁, hw₁_σ, hw₁_p⟩
        have hw_ne : w₀ ≠ w₁ := fun h ↦ hu_ne (hw₀_p.symm.trans ((congrArg _ h).trans hw₁_p))
        have hpair_top : ({w₀, w₁} : Finset _) ∈ Φ.nerveComplex j (j + 1 + (m + 1)) :=
          ((Φ.nerveComplex j (j + 1 + (m + 1))).isRelLowerSet_faces hσ'_mem).2
            (fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx1
              · exact hw₀_σ
              · rw [Finset.mem_singleton.mp hx1]; exact hw₁_σ)
            ⟨w₀, Finset.mem_insert_self _ _⟩
        have hsplit_phi : ∀ w : StageWord (fun s ↦ ↥(ω s).1) j (j + 1 + (m + 1)),
            splitFst (Nat.le_succ j) (Nat.le_add_right _ (m + 1)) w =
              splitFst (Nat.le_succ j) (Nat.le_add_right _ m) (Φ.nerveProj (by omega) w) := by
          intro w
          rw [Φ.nerveProj_apply]
          refine eq_of_forall_subWordCoordIndex_eq hn fun r ↦ ?_
          have h1 := subWordCoordIndex_xiVertex hn r (Nat.le_succ j) (Nat.le_add_right _ (m + 1))
            (splitFst (Nat.le_succ j) (Nat.le_add_right _ (m + 1)) w)
            (splitSnd (Nat.le_succ j) (Nat.le_add_right _ (m + 1)) w)
          rw [xiVertex_splitFst_splitSnd] at h1
          have h2 := subWordCoordIndex_xiVertex hn r (Nat.le_succ j) (Nat.le_add_right _ m)
            (splitFst (Nat.le_succ j) (Nat.le_add_right _ m) (phiVertex (by omega) w))
            (splitSnd (Nat.le_succ j) (Nat.le_add_right _ m) (phiVertex (by omega) w))
          rw [xiVertex_splitFst_splitSnd] at h2
          have h3 : subWordCoordIndex r w =
              2 * subWordCoordIndex r (phiVertex (by omega : j ≤ j + 1 + m) w) +
                ((lastCoord (by omega : j ≤ j + 1 + m) w).1 r : ℕ) := by
            conv_lhs =>
              rw [← stageWordSnoc_phiVertex_lastCoord (by omega : j ≤ j + 1 + m) w,
                subWordCoordIndex_stageWordSnoc hn]
            congr 2
            exact hn_two r
          have hsub1 : j + 1 + (m + 1) - (j + 1) = m + 1 := by omega
          have hsub2 : j + 1 + m - (j + 1) = m := by omega
          rw [hsub1] at h1; rw [hsub2] at h2
          have hl1 :
              subWordCoordIndex r (splitSnd (Nat.le_succ j) (Nat.le_add_right _ (m + 1)) w) <
              2 ^ (m + 1) := by
            have h := subWordCoordIndex_lt hn r
              (splitSnd (Nat.le_succ j) (Nat.le_add_right _ (m + 1)) w)
            rwa [hsub1, hn_two r] at h
          have hl2 : subWordCoordIndex r
              (splitSnd (Nat.le_succ j) (Nat.le_add_right _ m) (phiVertex (by omega) w)) <
              2 ^ m := by
            have h := subWordCoordIndex_lt hn r
              (splitSnd (Nat.le_succ j) (Nat.le_add_right _ m) (phiVertex (by omega) w))
            rwa [hsub2, hn_two r] at h
          have hlast_lt : ((lastCoord (by omega : j ≤ j + 1 + m) w).1 r : ℕ) < 2 :=
            (((lastCoord (by omega : j ≤ j + 1 + m) w).1 r).2).trans_eq (hn_two r)
          have hnr : (![2, 2] : Fin 2 → ℕ) r = 2 := hn_two r
          rw [hnr] at h1 h2
          rw [h3, h2] at h1
          have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
          have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by norm_num)
          have hd := congrArg (· / 2 ^ (m + 1)) h1
          have hrhs : (2 * (2 ^ m * subWordCoordIndex r
              (splitFst (Nat.le_succ j) (Nat.le_add_right _ m) (phiVertex (by omega) w)) +
              subWordCoordIndex r (splitSnd (Nat.le_succ j) (Nat.le_add_right _ m)
                (phiVertex (by omega) w))) +
              ((lastCoord (by omega : j ≤ j + 1 + m) w).1 r : ℕ)) =
              2 ^ (m + 1) * subWordCoordIndex r
                (splitFst (Nat.le_succ j) (Nat.le_add_right _ m) (phiVertex (by omega) w)) +
              (2 * subWordCoordIndex r (splitSnd (Nat.le_succ j) (Nat.le_add_right _ m)
                (phiVertex (by omega) w)) +
              ((lastCoord (by omega : j ≤ j + 1 + m) w).1 r : ℕ)) := by
            rw [hpow]; ring
          rw [hrhs, Nat.mul_add_div hp, Nat.mul_add_div hp,
            Nat.div_eq_zero_iff.mpr (Or.inr (by rw [hpow]; omega)),
            Nat.div_eq_zero_iff.mpr (Or.inr hl1)] at hd
          omega
        refine ⟨{w₀, w₁}, hpair_top, Finset.card_pair hw_ne, ?_⟩
        rw [Finset.image_insert, Finset.image_singleton, hsplit_phi, hsplit_phi, hw₀_p, hw₁_p,
          ← Finset.image_singleton, ← Finset.image_insert, hem_img]
    clear hunique_lift_ell
    have hℓ_eq : ℓ = j + 1 + (ℓ - (j + 1)) := by omega
    revert hjℓ
    generalize ℓ - (j + 1) = m at hℓ_eq
    subst hℓ_eq
    intro hjℓ
    obtain ⟨e, heN, he2, he_img⟩ := hsurj_m m
    have he_notM : e ∉ Φ.subcomplexMjkl (Nat.le_succ j) hjℓ := fun heM ↦ by
      rw [Φ.mem_subcomplexMjkl_iff] at heM
      obtain ⟨u, τ, _, hτ⟩ := heM
      have himg_single : e.image (splitFst (Nat.le_succ j) hjℓ) ⊆ {u} := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
        rw [← hτ] at hw
        rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩
        rw [splitFst_xiVertex]; exact Finset.mem_singleton_self u
      rw [he_img] at himg_single
      have hc := Finset.card_le_card himg_single
      rw [hf2, Finset.card_singleton] at hc
      omega
    exact ⟨⟨e, (mem_relativeCrossEdgeSet_iff hn hnc hjℓ).mpr ⟨⟨heN, he_notM⟩, he2⟩⟩,
      Subtype.ext he_img⟩

end Papers.arxiv_2510_23255
