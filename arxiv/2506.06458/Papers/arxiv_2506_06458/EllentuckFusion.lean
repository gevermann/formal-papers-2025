module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Waldemar Hołubowski, Sławomir Kusiński, "On the methods of reduction of some types of
Marczewski-Burstin measurable functions to continuous functions on products of perfect sets",
arXiv:2506.06458 (arXiv:2506.06458v2), https://arxiv.org/abs/2506.06458. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2506_06458.EllentuckStem
public import Papers.arxiv_2506_06458.SigmaIdealClosure

/-!
# Ellentuck $d$-Cube Fusion and $\sigma$-Closure Properties of $(r^d_0)$ and $(r^d)$

This module develops stagewise Ellentuck $d$-cube fusion together with the $\sigma$-ideal
properties of `IsStemMarczewskiRNull` and `IsMarczewskiRNull`, low-dimensional $\sigma$-algebra
closure, and counterexamples to literal $\sigma$-closure in dimension $d \ge 2$:

1. **Ellentuck $d$-cube fusion** (`ellentuckCube_fusion_empty_stagewise`,
   `ellentuckCube_fusion_empty`, `ellentuckCube_fusion_finiteSupport`, `ellentuckCube_fusion`,
   `exists_ellentuckSet_pi_disjoint_iUnion_finiteSupport`,
   `exists_ellentuckSet_pi_disjoint_iUnion`): relative stem-preserving countable avoidance for
   Ellentuck $d$-cubes across all dimensions $d \le \omega$.
2. **Countable union closure** (`IsStemMarczewskiRNull.iUnion`,
   `IsStemMarczewskiRNull.biUnion_countable`,
   `IsMarczewskiRNull.of_forall_isStemMarczewskiRNull_iUnion`,
   `IsMarczewskiR.of_forall_isStemMarczewskiR_iUnion`, `IsMarczewskiRNull.iUnion_of_le_one`,
   `IsMarczewskiR.iUnion_of_le_one`, `IsMarczewskiR.iInter_of_le_one`,
   `IsStemMarczewskiR.iUnion_of_le_one`, `IsStemMarczewskiR.iInter_of_le_one`).
3. **Singletons and $d \ge 2$ failure of literal $\sigma$-closure**
   (`isStemMarczewskiRNull_singleton`, `exists_isMarczewskiRNull_seq_dense_and_codense_of_two_le`,
   `exists_isMarczewskiRNull_not_iUnion_of_two_le`, `exists_isMarczewskiR_not_iUnion_of_two_le`,
   `exists_isStemMarczewskiR_not_iUnion_of_two_le`).

## Main declarations

- `Papers.arxiv_2506_06458.ellentuckCube_fusion_empty_stagewise`,
  `Papers.arxiv_2506_06458.ellentuckCube_fusion_empty`,
  `Papers.arxiv_2506_06458.ellentuckCube_fusion_finiteSupport`,
  `Papers.arxiv_2506_06458.ellentuckCube_fusion`,
  `Papers.arxiv_2506_06458.exists_ellentuckSet_pi_disjoint_iUnion_finiteSupport`,
  `Papers.arxiv_2506_06458.exists_ellentuckSet_pi_disjoint_iUnion`
- `Papers.arxiv_2506_06458.IsStemMarczewskiRNull.iUnion`,
  `Papers.arxiv_2506_06458.IsStemMarczewskiRNull.biUnion_countable`,
  `Papers.arxiv_2506_06458.IsMarczewskiRNull.of_forall_isStemMarczewskiRNull_iUnion`,
  `Papers.arxiv_2506_06458.IsMarczewskiR.of_forall_isStemMarczewskiR_iUnion`
- `Papers.arxiv_2506_06458.IsMarczewskiRNull.iUnion_of_le_one`,
  `Papers.arxiv_2506_06458.IsMarczewskiR.iUnion_of_le_one`,
  `Papers.arxiv_2506_06458.IsMarczewskiR.iInter_of_le_one`,
  `Papers.arxiv_2506_06458.IsStemMarczewskiR.iUnion_of_le_one`,
  `Papers.arxiv_2506_06458.IsStemMarczewskiR.iInter_of_le_one`
- `Papers.arxiv_2506_06458.isStemMarczewskiRNull_singleton`,
  `Papers.arxiv_2506_06458.exists_isMarczewskiRNull_seq_dense_and_codense_of_two_le`,
  `Papers.arxiv_2506_06458.exists_isMarczewskiRNull_not_iUnion_of_two_le`,
  `Papers.arxiv_2506_06458.exists_isMarczewskiR_not_iUnion_of_two_le`,
  `Papers.arxiv_2506_06458.exists_isStemMarczewskiR_not_iUnion_of_two_le`

## Source correspondence

In `continuous_reductions_v2.tex` (`arXiv:2506.06458v2`):
- Section 2 (Proposition at L365–367 and fusion proof L369–414):
  `ellentuckCube_fusion_empty_stagewise`, `ellentuckCube_fusion_empty`, `ellentuckCube_fusion`,
  `exists_ellentuckSet_pi_disjoint_iUnion`,
  `IsStemMarczewskiRNull.iUnion`, `IsMarczewskiRNull.of_forall_isStemMarczewskiRNull_iUnion`,
  `IsMarczewskiRNull.iUnion_of_le_one`, `exists_isMarczewskiRNull_not_iUnion_of_two_le`.
- Section 2 (Remark at L415):
  `IsMarczewskiR.of_forall_isStemMarczewskiR_iUnion`, `IsMarczewskiR.iUnion_of_le_one`,
  `IsMarczewskiR.iInter_of_le_one`, `exists_isMarczewskiR_not_iUnion_of_two_le`.

## Formalization Notes

- Section 2 (Proposition at L365–367 and Remark at L415): literal `IsMarczewskiRNull` and
  `IsMarczewskiR` fail countable union closure whenever $d \ge 2$ (witnessed by closed
  $(r^d_0)$-sets in `exists_isMarczewskiRNull_seq_dense_and_codense_of_two_le`), whereas the
  stem-preserving ideal `IsStemMarczewskiRNull` is unconditionally $\sigma$-additive and
  `IsMarczewskiRNull`/`IsMarczewskiR` are $\sigma$-complete for $d \le 1$.
-/

public section

namespace Papers.arxiv_2506_06458

open Set Filter Function Topology Descriptive
open scoped Papers.arxiv_2506_06458

section EllentuckCubeFusion

private def ellentuckSliceStem {d : ℕ∞} {n : ℕ} (I : CubeIdx d → Finset ℕ)
    (α : ∀ m : {m : CubeIdx d // m.1 < n}, {t : Finset ℕ // t ⊆ I m.1}) (m : CubeIdx d) :
    Finset ℕ :=
  if hm : m.1 < n then (α ⟨m, hm⟩).1 else ∅

private lemma ellentuckStageRefineList {d : ℕ∞} {n : ℕ}
    {A₀ : CubeIdx d → InfSubNat} {I : CubeIdx d → Finset ℕ}
    (hI_sub₀ : ∀ m, (I m : Set ℕ) ⊆ A₀ m)
    {Φ : (CubeIdx d → Finset ℕ) → (CubeIdx d → InfSubNat) → Prop}
    (hΦ_mono : ∀ t {C₁ C₂}, (∀ m, (C₂ m : Set ℕ) ⊆ C₁ m) → Φ t C₁ → Φ t C₂)
    (hΦ_dense : ∀ (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
      (∃ N : ℕ, ∀ m : CubeIdx d, N ≤ m.1 → t m = ∅) →
      (∀ m, FinsetLtInfSub (t m) (C m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
        (Set.univ.pi fun m ↦ ellentuckSet ∅ (A₀ m)) →
      ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧ Φ t C')
    (C_cur : CubeIdx d → InfSubNat)
    (hC_cur : ∀ m, (C_cur m : Set ℕ) ⊆ A₀ m ∧ FinsetLtInfSub (I m) (C_cur m))
    (l : List (∀ m : {m : CubeIdx d // m.1 < n}, {t : Finset ℕ // t ⊆ I m.1})) :
    ∃ C' : CubeIdx d → InfSubNat,
      (∀ m, (C' m : Set ℕ) ⊆ C_cur m) ∧
      ∀ α ∈ l, Φ (ellentuckSliceStem I α) C' := by
  classical
  induction l with
  | nil =>
    exact ⟨C_cur, fun _ ↦ Subset.rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons α₀ l ih =>
    obtain ⟨C₁, hC₁, hl⟩ := ih
    let t := ellentuckSliceStem I α₀
    have htC₁ : ∀ m, FinsetLtInfSub (t m) (C₁ m) := fun m ↦ by
      by_cases hm : m.1 < n
      · simp only [t, ellentuckSliceStem, hm, ↓reduceDIte]
        exact ((hC_cur m).2.mono_left (α₀ ⟨m, hm⟩).2).mono_right (hC₁ m)
      · simp [t, ellentuckSliceStem, hm]
    have hsub₀ : (Set.univ.pi fun m ↦ ellentuckSet (t m) (C₁ m)) ⊆
        (Set.univ.pi fun m ↦ ellentuckSet ∅ (A₀ m)) := fun X hX m _ ↦ by
      have hXm := (mem_ellentuckSet_iff_max_lt_min (htC₁ m)).mp (hX m (mem_univ m))
      dsimp only
      rw [ellentuckSet_empty, mem_infSubCube_iff]
      intro k hkX
      rcases hXm.2.1 hkX with hkC₁ | hkt
      · exact (hC_cur m).1 (hC₁ m hkC₁)
      · by_cases hm : m.1 < n
        · simp only [t, ellentuckSliceStem, hm, ↓reduceDIte] at hkt
          exact hI_sub₀ m ((α₀ ⟨m, hm⟩).2 hkt)
        · simp [t, ellentuckSliceStem, hm] at hkt
    have ht_fs : ∃ N : ℕ, ∀ m : CubeIdx d, N ≤ m.1 → t m = ∅ :=
      ⟨n, fun m hm ↦ by simp [t, ellentuckSliceStem, not_lt.mpr hm]⟩
    obtain ⟨C₂, hC₂, hΦ₂⟩ := hΦ_dense t C₁ ht_fs htC₁ hsub₀
    refine ⟨C₂, fun m ↦ (hC₂ m).trans (hC₁ m), fun β hβ ↦ ?_⟩
    rcases List.mem_cons.mp hβ with rfl | hβl
    · exact hΦ₂
    · exact hΦ_mono (ellentuckSliceStem I β) hC₂ (hl β hβl)

private structure EllentuckFusionState (d : ℕ∞) (A₀ : CubeIdx d → InfSubNat) (n : ℕ) where
  A : CubeIdx d → InfSubNat
  I : CubeIdx d → Finset ℕ
  hA_sub₀ : ∀ m, (A m : Set ℕ) ⊆ A₀ m
  hI_sub₀ : ∀ m, (I m : Set ℕ) ⊆ A₀ m
  hlt : ∀ m, FinsetLtInfSub (I m) (A m)
  hI_card : ∀ m, m.1 < n → (I m).card = n
  hI_empty : ∀ m, ¬ m.1 < n → I m = ∅

/-- **Stagewise Stemless Ellentuck $d$-Cube Fusion Theorem**: constructs a thinning
$B_m \subseteq A_{0,m}$ together with its finite initial segments $I_n(m) \subseteq B_m$ and
stagewise tails $C^*_n(m) \supseteq B_m \setminus I_n(m)$ satisfying a given same-stem monotone
property $\Phi_n(t, C^*_n)$ on all finite-support stems $t$ supported inside $I_n$. -/
theorem ellentuckCube_fusion_empty_stagewise {d : ℕ∞} (A₀ : CubeIdx d → InfSubNat)
    {Φ : ℕ → (CubeIdx d → Finset ℕ) → (CubeIdx d → InfSubNat) → Prop}
    (hΦ_mono : ∀ n t {C₁ C₂}, (∀ m, (C₂ m : Set ℕ) ⊆ C₁ m) → Φ n t C₁ → Φ n t C₂)
    (hΦ_dense : ∀ n (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
      (∃ N : ℕ, ∀ m : CubeIdx d, N ≤ m.1 → t m = ∅) →
      (∀ m, FinsetLtInfSub (t m) (C m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
        (Set.univ.pi fun m ↦ ellentuckSet ∅ (A₀ m)) →
      ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧ Φ n t C') :
    ∃ (B : CubeIdx d → InfSubNat)
      (I : ℕ → CubeIdx d → Finset ℕ) (Cstar : ℕ → CubeIdx d → InfSubNat),
      (∀ m, (B m : Set ℕ) ⊆ A₀ m) ∧
      (∀ n₁ n₂, n₁ ≤ n₂ → ∀ m, I n₁ m ⊆ I n₂ m) ∧
      (∀ m x, x ∈ B m → ∃ n, x ∈ I n m) ∧
      (∀ n m, ¬ m.1 < n → I n m = ∅) ∧
      (∀ n m, FinsetLtInfSub (I n m) (Cstar n m)) ∧
      (∀ n m, (B m : Set ℕ) ⊆ (I n m : Set ℕ) ∪ Cstar n m) ∧
      (∀ n m, (I n m : Set ℕ) ⊆ A₀ m ∧ (Cstar n m : Set ℕ) ⊆ A₀ m) ∧
      (∀ n (α : ∀ m : {m : CubeIdx d // m.1 < n}, {t : Finset ℕ // t ⊆ I n m.1}),
        Φ n (fun m ↦ if hm : m.1 < n then (α ⟨m, hm⟩).1 else ∅) (Cstar n)) := by
  classical
  let state0 : EllentuckFusionState d A₀ 0 :=
    { A := A₀
      I := fun _ ↦ ∅
      hA_sub₀ := fun _ ↦ Subset.rfl
      hI_sub₀ := fun _ ↦ by simp
      hlt := fun _ ↦ finsetLtInfSub_empty _
      hI_card := fun _ hm ↦ False.elim (Nat.not_lt_zero _ hm)
      hI_empty := fun _ _ ↦ rfl }
  have hstep : ∀ (n : ℕ) (st : EllentuckFusionState d A₀ n),
      ∃ (Cstar : CubeIdx d → InfSubNat) (st' : EllentuckFusionState d A₀ (n + 1)),
        (∀ m, (Cstar m : Set ℕ) ⊆ st.A m) ∧
        (∀ m, st.I m ⊆ st'.I m) ∧
        (∀ m, ((st'.I m : Set ℕ) ∪ st'.A m) ⊆ (st.I m : Set ℕ) ∪ Cstar m) ∧
        ∀ α : ∀ m : {m : CubeIdx d // m.1 < n}, {t : Finset ℕ // t ⊆ st.I m.1},
          Φ n (ellentuckSliceStem st.I α) Cstar := by
    intro n st
    let _ : Fintype {m : CubeIdx d // m.1 < n} := fintypeActiveLt d n
    let _ : ∀ m : {m : CubeIdx d // m.1 < n}, Fintype {t : Finset ℕ // t ⊆ st.I m.1} :=
      fun m ↦ Fintype.ofEquiv (st.I m.1).powerset
        { toFun := fun t ↦ ⟨t.1, Finset.mem_powerset.mp t.2⟩
          invFun := fun t ↦ ⟨t.1, Finset.mem_powerset.mpr t.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    let Assign := ∀ m : {m : CubeIdx d // m.1 < n}, {t : Finset ℕ // t ⊆ st.I m.1}
    obtain ⟨Cstar, hCs_sub, hΦ_list⟩ :=
      ellentuckStageRefineList st.hI_sub₀ (hΦ_mono n) (hΦ_dense n) st.A
        (fun m ↦ ⟨st.hA_sub₀ m, st.hlt m⟩) (Finset.univ : Finset Assign).toList
    let Inext : CubeIdx d → Finset ℕ := fun m ↦
      if m.1 < n then insert (Cstar m).min (st.I m)
      else if m.1 = n then (Cstar m).initialFinset (n + 1)
      else ∅
    let Anext : CubeIdx d → InfSubNat := fun m ↦
      if m.1 < n then (Cstar m).dropUpTo (Cstar m).min
      else if m.1 = n then (Cstar m).dropFinset ((Cstar m).initialFinset (n + 1))
      else Cstar m
    refine ⟨Cstar, {
      A := Anext
      I := Inext
      hA_sub₀ := fun m ↦ by
        dsimp only [Anext]
        split_ifs
        · exact (((Cstar m).dropUpTo_subset _).trans (hCs_sub m)).trans (st.hA_sub₀ m)
        · exact (((Cstar m).dropFinset_subset _).trans (hCs_sub m)).trans (st.hA_sub₀ m)
        · exact (hCs_sub m).trans (st.hA_sub₀ m)
      hI_sub₀ := fun m ↦ by
        dsimp only [Inext]
        split_ifs
        · rw [Finset.coe_insert, insert_subset_iff]
          exact ⟨st.hA_sub₀ m (hCs_sub m (Cstar m).min_mem), st.hI_sub₀ m⟩
        · rw [InfSubNat.coe_initialFinset]
          rintro _ ⟨i, -, rfl⟩
          exact st.hA_sub₀ m (hCs_sub m ((Cstar m).enum_mem i))
        · simp
      hlt := fun m ↦ by
        dsimp only [Inext, Anext]
        split_ifs with hlt heq
        · intro a ha b hb
          have hb' := InfSubNat.mem_dropUpTo_iff.mp hb
          rcases Finset.mem_insert.mp ha with rfl | haI
          · exact hb'.2
          · exact (st.hlt m a haI _ (hCs_sub m (Cstar m).min_mem)).trans hb'.2
        · exact InfSubNat.finsetLtInfSub_dropFinset _ _
        · simp
      hI_card := fun m hm' ↦ by
        dsimp only [Inext]
        split_ifs with hlt heq
        · have hnotMem : (Cstar m).min ∉ st.I m := fun hmem ↦
            (lt_irrefl _) (st.hlt m _ hmem _ (hCs_sub m (Cstar m).min_mem))
          simp [Finset.card_insert_of_notMem hnotMem, st.hI_card m hlt]
        · simp
        · omega
      hI_empty := fun m hm' ↦ by
        dsimp only [Inext]
        split_ifs with hlt heq
        · omega
        · omega
        · rfl
    }, hCs_sub, fun m ↦ ?_, fun m ↦ ?_,
      fun α ↦ hΦ_list α (Finset.mem_toList.mpr (Finset.mem_univ α))⟩
    · dsimp only [Inext]
      split_ifs with hlt heq
      · exact Finset.subset_insert _ _
      · simp [st.hI_empty m hlt]
      · simp [st.hI_empty m hlt]
    · dsimp only [Inext, Anext]
      split_ifs with hlt heq
      · rw [Finset.coe_insert]
        rintro k (hk | hk)
        · exact (eq_or_mem_of_mem_insert hk).elim
            (fun hEq ↦ Or.inr (hEq ▸ (Cstar m).min_mem)) Or.inl
        · exact Or.inr ((Cstar m).dropUpTo_subset _ hk)
      · rw [st.hI_empty m hlt, Finset.coe_empty, empty_union]
        rintro k (hk | hk)
        · obtain ⟨i, -, rfl⟩ := (InfSubNat.coe_initialFinset _ _ ▸ hk)
          exact (Cstar m).enum_mem i
        · exact (Cstar m).dropFinset_subset _ hk
      · rw [st.hI_empty m hlt, Finset.coe_empty, empty_union]
  choose Cstar nextState hCs_sub hI_mono_step hE_step hΦ_stage using hstep
  let st : ∀ n : ℕ, EllentuckFusionState d A₀ n :=
    fun n ↦ Nat.rec state0 (fun k s ↦ nextState k s) n
  have hI_mono : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → ∀ m, (st n₁).I m ⊆ (st n₂).I m := by
    intro n₁ n₂ hle m
    induction hle with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (hI_mono_step _ (st _) m)
  let E : ℕ → CubeIdx d → Set ℕ := fun k m ↦ ((st k).I m : Set ℕ) ∪ (st k).A m
  have hE_anti : ∀ m, Antitone (fun k ↦ E k m) := fun m ↦
    antitone_nat_of_succ_le fun k ↦
      (hE_step k (st k) m).trans (union_subset_union_right _ (hCs_sub k (st k) m))
  have hB_inf : ∀ m : CubeIdx d, (⋃ n : ℕ, ((st n).I m : Set ℕ)).Infinite := by
    intro m hfin
    let k : ℕ := hfin.toFinset.card + 1
    have hsub : (st (m.1 + k)).I m ⊆ hfin.toFinset := fun x hx ↦
      hfin.mem_toFinset.mpr (mem_iUnion.mpr ⟨m.1 + k, hx⟩)
    have hcard : ((st (m.1 + k)).I m).card = m.1 + k := (st (m.1 + k)).hI_card m (by omega)
    have hle : ((st (m.1 + k)).I m).card ≤ hfin.toFinset.card := Finset.card_le_card hsub
    omega
  let B : CubeIdx d → InfSubNat := fun m ↦ ⟨⋃ n : ℕ, ((st n).I m : Set ℕ), hB_inf m⟩
  have hB_sub₀ : ∀ m, (B m : Set ℕ) ⊆ A₀ m := fun m ↦ iUnion_subset fun n ↦ (st n).hI_sub₀ m
  have hB_sub_stage :
      ∀ n m, (B m : Set ℕ) ⊆ ((st n).I m : Set ℕ) ∪ Cstar n (st n) m := by
    intro n m
    refine iUnion_subset fun j ↦ ?_
    by_cases hjn : j ≤ n
    · exact (Finset.coe_subset.mpr (hI_mono hjn m)).trans subset_union_left
    · have hj1 : n + 1 ≤ j := by omega
      exact (subset_union_left.trans (hE_anti m hj1)).trans (hE_step n (st n) m)
  exact ⟨B, fun n ↦ (st n).I, fun n ↦ Cstar n (st n), hB_sub₀,
    fun n₁ n₂ hle m ↦ hI_mono hle m,
    fun m x hx ↦ mem_iUnion.mp hx,
    fun n m hm ↦ (st n).hI_empty m hm,
    fun n m ↦ ((st n).hlt m).mono_right (hCs_sub n (st n) m),
    hB_sub_stage,
    fun n m ↦ ⟨(st n).hI_sub₀ m, (hCs_sub n (st n) m).trans ((st n).hA_sub₀ m)⟩,
    fun n α ↦ hΦ_stage n (st n) α⟩

private lemma ellentuckCube_fusion_empty_fs {d : ℕ∞} (A₀ : CubeIdx d → InfSubNat)
    {Φ : ℕ → Set (CubeIdx d → InfSubNat) → Prop}
    (hΦ_mono : ∀ n {U V}, V ⊆ U → Φ n U → Φ n V)
    (hΦ_dense : ∀ n (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
      (∃ N : ℕ, ∀ m : CubeIdx d, N ≤ m.1 → t m = ∅) →
      (∀ m, FinsetLtInfSub (t m) (C m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
        (Set.univ.pi fun m ↦ ellentuckSet ∅ (A₀ m)) →
      ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
        Φ n (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m))) :
    ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A₀ m) ∧
      ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set (CubeIdx d → InfSubNat)),
        (∀ i, U i ∈ ellentuckCubes d ∧
          U i ⊆ (Set.univ.pi fun m ↦ ellentuckSet ∅ (A₀ m)) ∧
          IsClosed (U i) ∧ Φ n (U i)) ∧
        Pairwise (Disjoint on U) ∧
        (Set.univ.pi fun m ↦ ellentuckSet ∅ (B m)) ⊆ ⋃ i, U i := by
  classical
  obtain ⟨B, I, Cstar, hB_sub₀, -, hB_mem, hI_empty, hlt, hB_sub_stage, hIC_sub₀, hΦ_stage⟩ :=
    ellentuckCube_fusion_empty_stagewise A₀
      (Φ := fun n t C ↦ Φ n (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)))
      (fun n t _ _ hC h ↦ hΦ_mono n (Set.pi_mono fun m _ ↦ ellentuckSet_mono_right (t m) (hC m)) h)
      hΦ_dense
  refine ⟨B, hB_sub₀, fun n ↦ ?_⟩
  let _ : Fintype {m : CubeIdx d // m.1 < n} := fintypeActiveLt d n
  let _ : ∀ m : {m : CubeIdx d // m.1 < n}, Fintype {t : Finset ℕ // t ⊆ I n m.1} :=
    fun m ↦ Fintype.ofEquiv (I n m.1).powerset
      { toFun := fun t ↦ ⟨t.1, Finset.mem_powerset.mp t.2⟩
        invFun := fun t ↦ ⟨t.1, Finset.mem_powerset.mpr t.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let ι := ∀ m : {m : CubeIdx d // m.1 < n}, {t : Finset ℕ // t ⊆ I n m.1}
  let U : ι → Set (CubeIdx d → InfSubNat) := fun α ↦
    Set.univ.pi fun m ↦ ellentuckSet (ellentuckSliceStem (I n) α m) (Cstar n m)
  have htC : ∀ (α : ι) m,
      FinsetLtInfSub (ellentuckSliceStem (I n) α m) (Cstar n m) := fun α m ↦ by
    by_cases hm : m.1 < n
    · simp only [ellentuckSliceStem, hm, ↓reduceDIte]
      exact (hlt n m).mono_left (α ⟨m, hm⟩).2
    · simp [ellentuckSliceStem, hm]
  refine ⟨ι, inferInstance, U, fun α ↦ ?_, fun α₁ α₂ hne ↦ ?_, fun X hX ↦ ?_⟩
  · have hU_mem : U α ∈ ellentuckCubes d :=
      mem_ellentuckCubes_iff.mpr (isEllentuckCube_iff.mpr
        ⟨ellentuckSliceStem (I n) α, Cstar n, htC α, rfl⟩)
    have hU_sub : U α ⊆ Set.univ.pi fun m ↦ ellentuckSet ∅ (A₀ m) := fun Y hY m _ ↦ by
      have hYm := (mem_ellentuckSet_iff_max_lt_min (htC α m)).mp (hY m (mem_univ m))
      dsimp only
      rw [ellentuckSet_empty, mem_infSubCube_iff]
      intro k hkY
      rcases hYm.2.1 hkY with hkC | hkt
      · exact (hIC_sub₀ n m).2 hkC
      · by_cases hm : m.1 < n
        · simp only [ellentuckSliceStem, hm, ↓reduceDIte] at hkt
          exact (hIC_sub₀ n m).1 ((α ⟨m, hm⟩).2 hkt)
        · simp [ellentuckSliceStem, hm] at hkt
    exact ⟨hU_mem, hU_sub, (mem_ellentuckCubes_iff.mp hU_mem).isClosed, hΦ_stage n α⟩
  · obtain ⟨⟨m, hm⟩, hm_ne⟩ : ∃ m : {m : CubeIdx d // m.1 < n}, α₁ m ≠ α₂ m :=
      not_forall.mp (hne ∘ funext)
    refine Set.disjoint_left.mpr fun Y hY₁ hY₂ ↦ hm_ne (Subtype.ext ?_)
    have h1 := (mem_ellentuckSet_iff_max_lt_min (htC α₁ m)).mp (hY₁ m (mem_univ m))
    have h2 := (mem_ellentuckSet_iff_max_lt_min (htC α₂ m)).mp (hY₂ m (mem_univ m))
    simp only [ellentuckSliceStem, hm, ↓reduceDIte] at h1 h2
    have hIC : FinsetLtInfSub (I n m) (Cstar n m) := hlt n m
    ext k
    have hiff1 : k ∈ (α₁ ⟨m, hm⟩).1 ↔ k ∈ Y m ∧ k ∈ I n m :=
      ⟨fun hk ↦ ⟨h1.1 hk, (α₁ ⟨m, hm⟩).2 hk⟩, fun ⟨hkY, hkI⟩ ↦
        (h1.2.1 hkY).resolve_left fun hkC ↦ (lt_irrefl k) (hIC k hkI k hkC)⟩
    have hiff2 : k ∈ (α₂ ⟨m, hm⟩).1 ↔ k ∈ Y m ∧ k ∈ I n m :=
      ⟨fun hk ↦ ⟨h2.1 hk, (α₂ ⟨m, hm⟩).2 hk⟩, fun ⟨hkY, hkI⟩ ↦
        (h2.2.1 hkY).resolve_left fun hkC ↦ (lt_irrefl k) (hIC k hkI k hkC)⟩
    exact hiff1.trans hiff2.symm
  · have hex_α : ∀ m : {m : CubeIdx d // m.1 < n},
        ∃ t : {t : Finset ℕ // t ⊆ I n m.1},
          X m.1 ∈ ellentuckSet t.1 (Cstar n m.1) := by
      rintro ⟨m, hm⟩
      have hIC : FinsetLtInfSub (I n m) (Cstar n m) := hlt n m
      have hXB : (X m : Set ℕ) ⊆ (I n m : Set ℕ) ∪ Cstar n m := by
        have hm' := hX m (mem_univ m)
        dsimp only at hm'
        rw [ellentuckSet_empty, mem_infSubCube_iff] at hm'
        exact hm'.trans (hB_sub_stage n m)
      have hmem_app : X m ∈ ellentuckSet ∅
          (InfSubNat.appendFinset (I n m) (Cstar n m)) := by
        simpa [ellentuckSet_empty, mem_infSubCube_iff, InfSubNat.coe_appendFinset] using hXB
      rw [← iUnion_powerset_ellentuckSet hIC] at hmem_app
      obtain ⟨t, ht_pow, hXt⟩ := mem_iUnion₂.mp hmem_app
      exact ⟨⟨t, Finset.mem_powerset.mp ht_pow⟩, hXt⟩
    choose α hα using hex_α
    refine mem_iUnion.mpr ⟨α, fun m _ ↦ ?_⟩
    by_cases hm : m.1 < n
    · simpa [ellentuckSliceStem, hm] using hα ⟨m, hm⟩
    · have hXB : (X m : Set ℕ) ⊆ B m := by
        have hm' := hX m (mem_univ m)
        dsimp only at hm'
        rwa [ellentuckSet_empty, mem_infSubCube_iff] at hm'
      have hBC : (B m : Set ℕ) ⊆ Cstar n m := by
        simpa [hI_empty n m hm] using hB_sub_stage n m
      simpa [ellentuckSliceStem, hm, ellentuckSet_empty, mem_infSubCube_iff] using
        hXB.trans hBC

/-- **Reusable Stemless Ellentuck $d$-Cube Fusion Theorem**: given initial bases $A_0$ and a
sequence of downward-closed dense properties $\Phi_n$ on subcubes of
$\prod_{m < d} (\emptyset, A_{0,m})^\omega$, there exists a thinning $B_m \subseteq A_{0,m}$
whose stemless cube is covered at every stage $n$ by a finite pairwise-disjoint family of closed
Ellentuck subcubes satisfying $\Phi_n$. -/
theorem ellentuckCube_fusion_empty {d : ℕ∞} (A₀ : CubeIdx d → InfSubNat)
    {Φ : ℕ → Set (CubeIdx d → InfSubNat) → Prop}
    (hΦ_mono : ∀ n {U V}, V ⊆ U → Φ n U → Φ n V)
    (hΦ_dense : ∀ n (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
      (∀ m, FinsetLtInfSub (t m) (C m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
        (Set.univ.pi fun m ↦ ellentuckSet ∅ (A₀ m)) →
      ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
        Φ n (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m))) :
    ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A₀ m) ∧
      ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set (CubeIdx d → InfSubNat)),
        (∀ i, U i ∈ ellentuckCubes d ∧
          U i ⊆ (Set.univ.pi fun m ↦ ellentuckSet ∅ (A₀ m)) ∧
          IsClosed (U i) ∧ Φ n (U i)) ∧
        Pairwise (Disjoint on U) ∧
        (Set.univ.pi fun m ↦ ellentuckSet ∅ (B m)) ⊆ ⋃ i, U i :=
  ellentuckCube_fusion_empty_fs A₀ hΦ_mono fun n t C _ htC hsub ↦ hΦ_dense n t C htC hsub

/-- **Finite-Support Stem-Preserving Ellentuck $d$-Cube Fusion Theorem**: version of
`ellentuckCube_fusion` additionally supplying that every tested stem $t$ agrees with the initial
stem $s$ outside finitely many coordinates. -/
theorem ellentuckCube_fusion_finiteSupport {d : ℕ∞} (s : CubeIdx d → Finset ℕ)
    (A₀ : CubeIdx d → InfSubNat) (hsA₀ : ∀ m, FinsetLtInfSub (s m) (A₀ m))
    {Φ : ℕ → Set (CubeIdx d → InfSubNat) → Prop}
    (hΦ_mono : ∀ n {U V}, V ⊆ U → Φ n U → Φ n V)
    (hΦ_dense : ∀ n (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
      (∃ N : ℕ, ∀ m : CubeIdx d, N ≤ m.1 → t m = s m) →
      (∀ m, FinsetLtInfSub (t m) (C m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
        (Set.univ.pi fun m ↦ ellentuckSet (s m) (A₀ m)) →
      ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
        Φ n (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m))) :
    ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A₀ m) ∧
      ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set (CubeIdx d → InfSubNat)),
        (∀ i, U i ∈ ellentuckCubes d ∧
          U i ⊆ (Set.univ.pi fun m ↦ ellentuckSet (s m) (A₀ m)) ∧
          IsClosed (U i) ∧ Φ n (U i)) ∧
        Pairwise (Disjoint on U) ∧
        (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) ⊆ ⋃ i, U i := by
  let Φ₀ : ℕ → Set (CubeIdx d → InfSubNat) → Prop :=
    fun n W ↦ Φ n (ellentuckStemTranslate s '' W)
  have hΦ₀_mono : ∀ n {U V}, V ⊆ U → Φ₀ n U → Φ₀ n V :=
    fun n _ _ hVU hU ↦ hΦ_mono n (image_mono hVU) hU
  have hΦ₀_dense : ∀ n (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
      (∃ N : ℕ, ∀ m : CubeIdx d, N ≤ m.1 → t m = ∅) →
      (∀ m, FinsetLtInfSub (t m) (C m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
        (Set.univ.pi fun m ↦ ellentuckSet ∅ (A₀ m)) →
      ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
        Φ₀ n (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) := by
    intro n t C ⟨N, hN⟩ htC hsub
    have hsubC : ∀ m, (C m : Set ℕ) ⊆ A₀ m := fun m ↦ by
      let Z : CubeIdx d → InfSubNat := fun k ↦ InfSubNat.appendFinset (t k) (C k)
      have hZA : (Z m : Set ℕ) ⊆ A₀ m := by
        have hm := hsub (fun k _ ↦ appendFinset_mem_ellentuckSet (htC k)) m (mem_univ m)
        dsimp only at hm
        rwa [ellentuckSet_empty, mem_infSubCube_iff] at hm
      dsimp only [Z] at hZA
      rw [InfSubNat.coe_appendFinset] at hZA
      exact subset_union_right.trans hZA
    have hstC : ∀ m, FinsetLtInfSub (s m ∪ t m) (C m) := fun m ↦
      FinsetLtInfSub.union_iff.mpr ⟨(hsA₀ m).mono_right (hsubC m), htC m⟩
    have hst_fs : ∃ N : ℕ, ∀ m : CubeIdx d, N ≤ m.1 → s m ∪ t m = s m :=
      ⟨N, fun m hm ↦ by simp [hN m hm]⟩
    have hsub_s : (Set.univ.pi fun m ↦ ellentuckSet (s m ∪ t m) (C m)) ⊆
        Set.univ.pi fun m ↦ ellentuckSet (s m) (A₀ m) := by
      rw [← image_ellentuckStemTranslate_pi hsA₀ htC hsub]
      exact (image_ellentuckStemTranslate_mem_ellentuckCubes hsA₀
        (mem_ellentuckCubes_iff.mpr (isEllentuckCube_iff.mpr ⟨t, C, htC, rfl⟩)) hsub).2
    obtain ⟨C', hC', hΦ'⟩ := hΦ_dense n (fun m ↦ s m ∪ t m) C hst_fs hstC hsub_s
    have hsub' : (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) ⊆
        Set.univ.pi fun m ↦ ellentuckSet ∅ (A₀ m) :=
      (Set.pi_mono fun m _ ↦ ellentuckSet_mono_right (t m) (hC' m)).trans hsub
    have himg := image_ellentuckStemTranslate_pi hsA₀ (fun m ↦ (htC m).mono_right (hC' m)) hsub'
    exact ⟨C', hC', by dsimp only [Φ₀]; rwa [himg]⟩
  obtain ⟨B, hB, hcov₀⟩ := ellentuckCube_fusion_empty_fs A₀ hΦ₀_mono hΦ₀_dense
  refine ⟨B, hB, fun n ↦ ?_⟩
  obtain ⟨ι, _, U₀, hU₀, hdisj₀, hcov_n⟩ := hcov₀ n
  let U : ι → Set (CubeIdx d → InfSubNat) := fun i ↦ ellentuckStemTranslate s '' U₀ i
  refine ⟨ι, inferInstance, U, fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_, ?_⟩
  · have himg := image_ellentuckStemTranslate_mem_ellentuckCubes hsA₀ (hU₀ i).1 (hU₀ i).2.1
    exact ⟨himg.1, himg.2, (mem_ellentuckCubes_iff.mp himg.1).isClosed, (hU₀ i).2.2.2⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨X₁, hX₁, rfl⟩ ⟨X₂, hX₂, hEq⟩
    have hX₁_eq : X₁ = X₂ := by
      rw [← ellentuckStemStrip_ellentuckStemTranslate_of_mem hsA₀ ((hU₀ i₁).2.1 hX₁),
        ← ellentuckStemStrip_ellentuckStemTranslate_of_mem hsA₀ ((hU₀ i₂).2.1 hX₂), hEq]
    exact Set.disjoint_left.mp (hdisj₀ hne) hX₁ (hX₁_eq ▸ hX₂)
  · rw [← image_ellentuckStemTranslate_pi_empty hsA₀ hB, ← image_iUnion]
    exact image_mono hcov_n

/-- **Reusable Stem-Preserving Ellentuck $d$-Cube Fusion Theorem**: deduced for arbitrary initial
stems $s_m < A_{0,m}$ from `ellentuckCube_fusion_empty` via `ellentuckStemTranslate`. -/
theorem ellentuckCube_fusion {d : ℕ∞} (s : CubeIdx d → Finset ℕ) (A₀ : CubeIdx d → InfSubNat)
    (hsA₀ : ∀ m, FinsetLtInfSub (s m) (A₀ m))
    {Φ : ℕ → Set (CubeIdx d → InfSubNat) → Prop}
    (hΦ_mono : ∀ n {U V}, V ⊆ U → Φ n U → Φ n V)
    (hΦ_dense : ∀ n (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
      (∀ m, FinsetLtInfSub (t m) (C m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
        (Set.univ.pi fun m ↦ ellentuckSet (s m) (A₀ m)) →
      ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
        Φ n (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m))) :
    ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A₀ m) ∧
      ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set (CubeIdx d → InfSubNat)),
        (∀ i, U i ∈ ellentuckCubes d ∧
          U i ⊆ (Set.univ.pi fun m ↦ ellentuckSet (s m) (A₀ m)) ∧
          IsClosed (U i) ∧ Φ n (U i)) ∧
        Pairwise (Disjoint on U) ∧
        (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) ⊆ ⋃ i, U i :=
  ellentuckCube_fusion_finiteSupport s A₀ hsA₀ hΦ_mono
    fun n t C _ htC hsub ↦ hΦ_dense n t C htC hsub

/-- Relative finite-support-stem countable avoidance for Ellentuck $d$-cubes. -/
theorem exists_ellentuckSet_pi_disjoint_iUnion_finiteSupport {d : ℕ∞}
    (s : CubeIdx d → Finset ℕ) (A₀ : CubeIdx d → InfSubNat)
    (hsA₀ : ∀ m, FinsetLtInfSub (s m) (A₀ m)) {S : ℕ → Set (CubeIdx d → InfSubNat)}
    (hS : ∀ n (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
      (∃ N : ℕ, ∀ m : CubeIdx d, N ≤ m.1 → t m = s m) →
      (∀ m, FinsetLtInfSub (t m) (C m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
        (Set.univ.pi fun m ↦ ellentuckSet (s m) (A₀ m)) →
      ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
        Disjoint (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) (S n)) :
    ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A₀ m) ∧
      Disjoint (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) (⋃ n, S n) := by
  obtain ⟨B, hB, hcov⟩ := ellentuckCube_fusion_finiteSupport s A₀ hsA₀
    (Φ := fun n W ↦ Disjoint W (S n)) (fun _ _ _ hVU hU ↦ hU.mono_left hVU) hS
  refine ⟨B, hB, disjoint_iUnion_right.mpr fun n ↦ ?_⟩
  obtain ⟨ι, _, U, hU, -, hBcov⟩ := hcov n
  exact (disjoint_iUnion_left.mpr fun i ↦ (hU i).2.2.2).mono_left hBcov

/-- Relative stem-preserving countable avoidance for Ellentuck $d$-cubes. -/
theorem exists_ellentuckSet_pi_disjoint_iUnion {d : ℕ∞}
    (s : CubeIdx d → Finset ℕ) (A₀ : CubeIdx d → InfSubNat)
    (hsA₀ : ∀ m, FinsetLtInfSub (s m) (A₀ m)) {S : ℕ → Set (CubeIdx d → InfSubNat)}
    (hS : ∀ n (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
      (∀ m, FinsetLtInfSub (t m) (C m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
        (Set.univ.pi fun m ↦ ellentuckSet (s m) (A₀ m)) →
      ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
        Disjoint (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) (S n)) :
    ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A₀ m) ∧
      Disjoint (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) (⋃ n, S n) :=
  exists_ellentuckSet_pi_disjoint_iUnion_finiteSupport s A₀ hsA₀
    fun n t C _ htC hsub ↦ hS n t C htC hsub

end EllentuckCubeFusion

section SigmaClosureAndLowDim

/-- Countable unions of stem-preserving $(r^d_0)$-sets satisfy `IsStemMarczewskiRNull` in every
dimension $d \le \omega$. -/
theorem IsStemMarczewskiRNull.iUnion {d : ℕ∞} {S : ℕ → Set (CubeIdx d → InfSubNat)}
    (hS : ∀ n : ℕ, IsStemMarczewskiRNull (S n)) :
    IsStemMarczewskiRNull (⋃ n, S n) := by
  rw [isStemMarczewskiRNull_iff]
  intro s A₀ hsA₀
  exact exists_ellentuckSet_pi_disjoint_iUnion s A₀ hsA₀ fun n t C htC _ ↦
    (isStemMarczewskiRNull_iff.mp (hS n)) t C htC

/-- Countable bounded union closure for `IsStemMarczewskiRNull`. -/
theorem IsStemMarczewskiRNull.biUnion_countable {d : ℕ∞} {ι : Type*} {s : Set ι}
    (hs : s.Countable) {S : ι → Set (CubeIdx d → InfSubNat)}
    (hS : ∀ i ∈ s, IsStemMarczewskiRNull (S i)) :
    IsStemMarczewskiRNull (⋃ i ∈ s, S i) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using isStemMarczewskiRNull_empty d
  · obtain ⟨f, rfl⟩ := hs.exists_eq_range hne
    rw [biUnion_range]
    exact IsStemMarczewskiRNull.iUnion fun n ↦ hS (f n) (mem_range_self n)

/-- Countable unions of stem-preserving $(r^d_0)$-sets satisfy `IsMarczewskiRNull`. -/
theorem IsMarczewskiRNull.of_forall_isStemMarczewskiRNull_iUnion {d : ℕ∞}
    {S : ℕ → Set (CubeIdx d → InfSubNat)} (hS : ∀ n : ℕ, IsStemMarczewskiRNull (S n)) :
    IsMarczewskiRNull (⋃ n, S n) :=
  (IsStemMarczewskiRNull.iUnion hS).isMarczewskiRNull

/-- Countable unions of stem-preserving $(r^d)$-sets satisfy the stem-changing `IsMarczewskiR`
property in every dimension $d \le \omega$. -/
theorem IsMarczewskiR.of_forall_isStemMarczewskiR_iUnion {d : ℕ∞}
    {S : ℕ → Set (CubeIdx d → InfSubNat)} (hS : ∀ n : ℕ, IsStemMarczewskiR (S n)) :
    IsMarczewskiR (⋃ n, S n) := by
  rw [isMarczewskiR_iff_subset_or_disjoint]
  intro P hP
  rw [mem_ellentuckCubes_iff, isEllentuckCube_iff] at hP
  rcases hP with ⟨s, A₀, hsA₀, rfl⟩
  by_cases hex : ∃ n : ℕ, ∃ Q ∈ ellentuckCubes d,
      Q ⊆ (Set.univ.pi fun m ↦ ellentuckSet (s m) (A₀ m)) ∧ Q ⊆ S n
  · obtain ⟨n, Q, hQ, hQP, hQS⟩ := hex
    exact ⟨Q, hQ, hQP, Or.inl (hQS.trans (subset_iUnion S n))⟩
  · have havoid : ∀ n (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
        (∀ m, FinsetLtInfSub (t m) (C m)) →
        (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
          (Set.univ.pi fun m ↦ ellentuckSet (s m) (A₀ m)) →
        ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
          Disjoint (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) (S n) := by
      intro n t C htC hsub
      obtain ⟨C', hC', hsubS | hdisjS⟩ := (isStemMarczewskiR_iff.mp (hS n)) t C htC
      · exfalso
        refine hex ⟨n, Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m),
          mem_ellentuckCubes_iff.mpr (isEllentuckCube_iff.mpr
            ⟨t, C', fun m ↦ (htC m).mono_right (hC' m), rfl⟩),
          (Set.pi_mono fun m _ ↦ ellentuckSet_mono_right (t m) (hC' m)).trans hsub, hsubS⟩
      · exact ⟨C', hC', hdisjS⟩
    obtain ⟨B, hBA₀, hdisj⟩ := exists_ellentuckSet_pi_disjoint_iUnion s A₀ hsA₀ havoid
    exact ⟨Set.univ.pi fun m ↦ ellentuckSet (s m) (B m),
      mem_ellentuckCubes_iff.mpr (isEllentuckCube_iff.mpr
        ⟨s, B, fun m ↦ (hsA₀ m).mono_right (hBA₀ m), rfl⟩),
      fun f hf m _ ↦ ellentuckSet_mono_right (s m) (hBA₀ m) (hf m (mem_univ m)), Or.inr hdisj⟩

/-- In dimension $d \le 1$, `IsMarczewskiRNull` is closed under countable unions. -/
theorem IsMarczewskiRNull.iUnion_of_le_one {d : ℕ∞} (hd : d ≤ 1)
    {S : ℕ → Set (CubeIdx d → InfSubNat)} (hS : ∀ n : ℕ, IsMarczewskiRNull (S n)) :
    IsMarczewskiRNull (⋃ n, S n) :=
  (isStemMarczewskiRNull_iff_of_le_one hd).mp <|
    IsStemMarczewskiRNull.iUnion fun n ↦ (isStemMarczewskiRNull_iff_of_le_one hd).mpr (hS n)

private lemma isMarczewskiR_zero (S : Set (CubeIdx 0 → InfSubNat)) : IsMarczewskiR S := by
  have hemp : ∀ m : CubeIdx 0, False := fun m ↦ absurd m.2 (not_lt_of_ge zero_le)
  rw [isMarczewskiR_iff_subset_or_disjoint]
  intro P hP
  refine ⟨P, hP, Subset.rfl, ?_⟩
  by_cases hne : S.Nonempty
  · obtain ⟨g, hg⟩ := hne
    refine Or.inl fun f _ ↦ ?_
    have hfg : f = g := funext fun m ↦ False.elim (hemp m)
    exact hfg ▸ hg
  · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hne ▸ disjoint_bot_right)

/-- In dimension $d \le 1$, `IsMarczewskiR` is closed under countable unions. -/
theorem IsMarczewskiR.iUnion_of_le_one {d : ℕ∞} (hd : d ≤ 1)
    {S : ℕ → Set (CubeIdx d → InfSubNat)} (hS : ∀ n : ℕ, IsMarczewskiR (S n)) :
    IsMarczewskiR (⋃ n, S n) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact isMarczewskiR_zero (⋃ n, S n)
  · have hd1 : d = 1 := le_antisymm hd (Order.one_le_iff_ne_zero.mpr hd0)
    subst hd1
    let e : (CubeIdx 1 → InfSubNat) ≃ₜ InfSubNat := Homeomorph.funUnique (CubeIdx 1) InfSubNat
    have hcr : ∀ n : ℕ, IsCompletelyRamsey (e.symm ⁻¹' (S n)) := fun n ↦ by
      have hpre : e ⁻¹' (e.symm ⁻¹' (S n)) = S n := by ext f; simp
      exact isMarczewskiR_one_iff.mp (hpre ▸ hS n)
    have hcr_u : IsCompletelyRamsey (⋃ n, e.symm ⁻¹' (S n)) :=
      Descriptive.IsCompletelyRamsey.iUnion hcr
    have hpre_u : e ⁻¹' (⋃ n, e.symm ⁻¹' (S n)) = ⋃ n, S n := by
      ext f; simp
    exact hpre_u ▸ isMarczewskiR_one_iff.mpr hcr_u

/-- In dimension $d \le 1$, `IsMarczewskiR` is closed under countable intersections. -/
theorem IsMarczewskiR.iInter_of_le_one {d : ℕ∞} (hd : d ≤ 1)
    {S : ℕ → Set (CubeIdx d → InfSubNat)} (hS : ∀ n : ℕ, IsMarczewskiR (S n)) :
    IsMarczewskiR (⋂ n, S n) := by
  rw [isMarczewskiR_def, ← isMarczewskiBurstin_compl_iff, compl_iInter]
  exact IsMarczewskiR.iUnion_of_le_one hd fun n ↦ (hS n).compl

/-- In dimension $d \le 1$, `IsStemMarczewskiR` is closed under countable unions. -/
theorem IsStemMarczewskiR.iUnion_of_le_one {d : ℕ∞} (hd : d ≤ 1)
    {S : ℕ → Set (CubeIdx d → InfSubNat)} (hS : ∀ n : ℕ, IsStemMarczewskiR (S n)) :
    IsStemMarczewskiR (⋃ n, S n) :=
  (isStemMarczewskiR_iff_of_le_one hd).mpr <|
    IsMarczewskiR.iUnion_of_le_one hd fun n ↦ (isStemMarczewskiR_iff_of_le_one hd).mp (hS n)

/-- In dimension $d \le 1$, `IsStemMarczewskiR` is closed under countable intersections. -/
theorem IsStemMarczewskiR.iInter_of_le_one {d : ℕ∞} (hd : d ≤ 1)
    {S : ℕ → Set (CubeIdx d → InfSubNat)} (hS : ∀ n : ℕ, IsStemMarczewskiR (S n)) :
    IsStemMarczewskiR (⋂ n, S n) := by
  rw [← isStemMarczewskiR_compl_iff, compl_iInter]
  exact IsStemMarczewskiR.iUnion_of_le_one hd fun n ↦ (hS n).compl

/-- Every singleton in $([\omega]^\omega)^d$ ($0 < d$) satisfies `IsStemMarczewskiRNull`. -/
theorem isStemMarczewskiRNull_singleton {d : ℕ∞} (hd : 0 < d) (g : CubeIdx d → InfSubNat) :
    IsStemMarczewskiRNull ({g} : Set (CubeIdx d → InfSubNat)) := by
  classical
  let i0 : CubeIdx d := ⟨0, hd⟩
  rw [isStemMarczewskiRNull_iff]
  intro s A hsA
  obtain ⟨Z, hZA, hZD⟩ :=
    isRamseyNull_iff.mp (Descriptive.isRamseyNull_singleton (g i0)) (s i0) (A i0) (hsA i0)
  refine ⟨Function.update A i0 Z, fun m ↦ ?_, Set.disjoint_left.mpr fun f hf hfg ↦ ?_⟩
  · rcases eq_or_ne m i0 with rfl | hne
    · simpa using hZA
    · simp [hne]
  · subst hfg
    exact Set.disjoint_left.mp hZD (by simpa using hf i0 (mem_univ i0)) rfl

end SigmaClosureAndLowDim

section HigherDimCounterexamples

private lemma enum_eq_max_of_isNatInitialSegment {t : Finset ℕ} {Y : InfSubNat} {k : ℕ}
    (hinit : IsNatInitialSegment t ↑Y) (hcard : t.card = k + 1) :
    Y.enum k = t.max' (Finset.card_pos.mp (by omega)) := by
  have hne : t.Nonempty := Finset.card_pos.mp (by omega)
  have himg : (↑t : Set ℕ) = Y.enum '' Set.Iio (k + 1) := by
    simpa [hcard] using isNatInitialSegment_coe_iff_eq_image_enum_Iio.mp hinit
  have hk_mem : Y.enum k ∈ t := Finset.mem_coe.mp (himg ▸ ⟨k, Nat.lt_succ_self k, rfl⟩)
  obtain ⟨j, hj_lt, hj_eq⟩ : t.max' hne ∈ Y.enum '' Set.Iio (k + 1) :=
    himg ▸ Finset.max'_mem t hne
  exact le_antisymm (Finset.le_max' t _ hk_mem)
    (hj_eq ▸ Y.enum_le_enum.mpr (Nat.lt_succ_iff.mp hj_lt))

private lemma enum_appendFinset_card_add {t : Finset ℕ} {C : InfSubNat}
    (htC : FinsetLtInfSub t C) (j : ℕ) :
    (InfSubNat.appendFinset t C).enum (t.card + j) = C.enum j := by
  let Y := InfSubNat.appendFinset t C
  have hinit : IsNatInitialSegment t ↑Y := InfSubNat.isNatInitialSegment_appendFinset htC
  have himg_lt : (↑t : Set ℕ) = Y.enum '' Set.Iio t.card :=
    isNatInitialSegment_coe_iff_eq_image_enum_Iio.mp hinit
  let g : ℕ → ℕ := fun r ↦ Y.enum (t.card + r)
  have hg_strict : StrictMono g := fun r₁ r₂ hr ↦ Y.strictMono_enum (Nat.add_lt_add_left hr _)
  have hrange : Set.range g = (C : Set ℕ) := by
    ext x
    simp only [g, Set.mem_range]
    refine ⟨?_, fun hxC ↦ ?_⟩
    · rintro ⟨r, rfl⟩
      have hmemY : Y.enum (t.card + r) ∈ Y := Y.enum_mem _
      refine (InfSubNat.mem_appendFinset_iff.mp hmemY).resolve_left fun hmt ↦ ?_
      have hmt' : Y.enum (t.card + r) ∈ (t : Set ℕ) := hmt
      rw [himg_lt] at hmt'
      obtain ⟨i, hi_lt, hi_eq⟩ := hmt'
      have h_lt : i < t.card := Set.mem_Iio.mp hi_lt
      have h_eq : i = t.card + r := Y.enum_injective hi_eq
      omega
    · have hxY : x ∈ Y := InfSubNat.mem_appendFinset_iff.mpr (Or.inr hxC)
      obtain ⟨i, rfl⟩ := Y.mem_iff_exists_enum_eq.mp hxY
      have hnot_lt : ¬ i < t.card := fun hlt ↦ by
        have hmt : Y.enum i ∈ t := Finset.mem_coe.mp (himg_lt ▸ ⟨i, hlt, rfl⟩)
        exact (lt_irrefl _) (htC _ hmt _ hxC)
      exact ⟨i - t.card, congrArg Y.enum (Nat.add_sub_of_le (Nat.le_of_not_lt hnot_lt))⟩
  have hC_eq : InfSubNat.ofStrictMono g hg_strict = C := SetLike.ext' hrange
  have hlen := congrFun (InfSubNat.enum_ofStrictMono g hg_strict) j
  rw [hC_eq] at hlen
  exact hlen.symm

private lemma exists_mem_ellentuckSet_pi_enum_lt {d : ℕ∞} {p q : CubeIdx d} (hpq : p ≠ q)
    {t : CubeIdx d → Finset ℕ} {B : CubeIdx d → InfSubNat}
    (htB : ∀ m, FinsetLtInfSub (t m) (B m)) :
    ∃ f ∈ Set.univ.pi fun m ↦ ellentuckSet (t m) (B m),
      ∀ i ≥ (t q).card, (f p).enum i < (f q).enum i := by
  classical
  let Yp := InfSubNat.appendFinset (t p) (B p)
  let kq : ℕ := (t q).card
  choose nextB hnextB using fun bound : ℕ ↦ (B q).infinite.exists_gt bound
  let c : ℕ → ℕ := fun j ↦
    Nat.rec (nextB (Yp.enum kq)) (fun r prev ↦ nextB (max prev (Yp.enum (kq + r + 1)))) j
  have hc_mem : ∀ j, c j ∈ B q := fun j ↦ by
    cases j <;> exact (hnextB _).1
  have hc_gt : ∀ j, Yp.enum (kq + j) < c j := fun j ↦ by
    cases j with
    | zero => simpa [c] using (hnextB (Yp.enum kq)).2
    | succ r => exact (le_max_right _ _).trans_lt (hnextB _).2
  have hc_strict : StrictMono c := strictMono_nat_of_lt_succ fun j ↦
    (le_max_left _ _).trans_lt (hnextB _).2
  let Cq := InfSubNat.ofStrictMono c hc_strict
  have hCq_sub : (Cq : Set ℕ) ⊆ B q := by
    rintro _ ⟨j, rfl⟩
    exact hc_mem j
  let Yq := InfSubNat.appendFinset (t q) Cq
  let f : CubeIdx d → InfSubNat := fun m ↦
    if m = p then Yp else if m = q then Yq else InfSubNat.appendFinset (t m) (B m)
  refine ⟨f, fun m _ ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp only [f]
    split_ifs with hmp hmq
    · rw [hmp]; exact appendFinset_mem_ellentuckSet (htB p)
    · rw [hmq]; exact ellentuckSet_mono_right (t q) hCq_sub
        (appendFinset_mem_ellentuckSet ((htB q).mono_right hCq_sub))
    · exact appendFinset_mem_ellentuckSet (htB m)
  · have hEq : i = kq + (i - kq) := (Nat.add_sub_of_le hi).symm
    rw [hEq]
    have hfp : f p = Yp := by simp [f]
    have hfq : f q = Yq := by simp [f, hpq.symm]
    rw [hfp, hfq, enum_appendFinset_card_add ((htB q).mono_right hCq_sub) (i - kq),
      show Cq.enum (i - kq) = c (i - kq) from
        congrFun (InfSubNat.enum_ofStrictMono c hc_strict) (i - kq)]
    exact hc_gt (i - kq)

/-- **Closed Counterexample Sequence to Literal $\sigma$-Closure for $d \ge 2$**: whenever
$2 \le d \le \omega$, there exists a sequence of closed $(r^d_0)$-sets $S_n$ whose union
$\bigcup_{n \in \mathbb{N}} S_n$ is both dense and codense on every Ellentuck $d$-cube, and
therefore fails both `IsMarczewskiRNull` and `IsMarczewskiR`. -/
theorem exists_isMarczewskiRNull_seq_dense_and_codense_of_two_le {d : ℕ∞} (hd : (2 : ℕ∞) ≤ d) :
    ∃ S : ℕ → Set (CubeIdx d → InfSubNat),
      (∀ n : ℕ, IsClosed (S n) ∧ IsMarczewskiRNull (S n)) ∧
      (∀ V ∈ ellentuckCubes d,
        (V ∩ ⋃ n : ℕ, S n).Nonempty ∧ (V ∩ (⋃ n : ℕ, S n)ᶜ).Nonempty) ∧
      ¬ IsMarczewskiRNull (⋃ n : ℕ, S n) ∧
      ¬ IsMarczewskiR (⋃ n : ℕ, S n) := by
  classical
  let i0 : CubeIdx d := ⟨0, lt_of_lt_of_le (by decide : (0 : ℕ∞) < 2) hd⟩
  let i1 : CubeIdx d := ⟨1, lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hd⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by simpa [i0, i1] using congrArg Subtype.val h
  let S : ℕ → Set (CubeIdx d → InfSubNat) :=
    fun n ↦ {f | ∀ i ≥ n, (f i0).enum i < (f i1).enum i}
  have hS_closed : ∀ n : ℕ, IsClosed (S n) := fun n ↦ by
    have hEq : S n = ⋂ i : {i : ℕ // n ≤ i},
        {f : CubeIdx d → InfSubNat | (f i0).enum i.1 < (f i1).enum i.1} := by
      ext f
      simp [S]
    rw [hEq]
    refine isClosed_iInter fun i ↦ ?_
    have hcont : Continuous (fun f : CubeIdx d → InfSubNat ↦
        ((f i0).enum i.1, (f i1).enum i.1)) :=
      ((InfSubNat.continuous_enum i.1).comp (continuous_apply i0)).prodMk
        ((InfSubNat.continuous_enum i.1).comp (continuous_apply i1))
    exact (isClosed_discrete {p : ℕ × ℕ | p.1 < p.2}).preimage hcont
  have hS_null : ∀ n : ℕ, IsMarczewskiRNull (S n) := by
    intro n
    rw [isMarczewskiRNull_iff_disjoint]
    intro U hU
    rw [mem_ellentuckCubes_iff, isEllentuckCube_iff] at hU
    rcases hU with ⟨s, A, hsA, rfl⟩
    let k : ℕ := max n (max (s i0).card (s i1).card)
    let W1 := InfSubNat.appendFinset (s i1) (A i1)
    have hW1 : W1 ∈ ellentuckSet (s i1) (A i1) := appendFinset_mem_ellentuckSet (hsA i1)
    let t1 := W1.initialFinset (k + 1)
    let B1 := (A i1).dropFinset t1
    have ht1_card : t1.card = k + 1 := W1.card_initialFinset (k + 1)
    have ht1_ne : t1.Nonempty := Finset.card_pos.mp (by omega)
    have hsub1 : ellentuckSet t1 B1 ⊆ ellentuckSet (s i1) (A i1) :=
      ellentuckSet_initialFinset_dropFinset_subset hW1 (by omega)
    let W0 := InfSubNat.appendFinset (s i0) (A i0)
    have hW0 : W0 ∈ ellentuckSet (s i0) (A i0) := appendFinset_mem_ellentuckSet (hsA i0)
    let s0' := W0.initialFinset k
    let A0' := (A i0).dropFinset s0'
    have hs0'_card : s0'.card = k := W0.card_initialFinset k
    have hs0'A0' : FinsetLtInfSub s0' A0' := InfSubNat.finsetLtInfSub_dropFinset (A i0) s0'
    have hsub0' : ellentuckSet s0' A0' ⊆ ellentuckSet (s i0) (A i0) :=
      ellentuckSet_initialFinset_dropFinset_subset hW0 (by omega)
    obtain ⟨a, haA0', ha_gt⟩ := A0'.infinite.exists_gt (t1.max' ht1_ne)
    let t0 : Finset ℕ := insert a s0'
    let B0 : InfSubNat := A0'.dropFinset t0
    have ha_notMem : a ∉ s0' := fun h ↦ (lt_irrefl a) (hs0'A0' a h a haA0')
    have ht0_card : t0.card = k + 1 := by
      simp [t0, Finset.card_insert_of_notMem ha_notMem, hs0'_card]
    have ht0_ne : t0.Nonempty := Finset.card_pos.mp (by omega)
    have ht0_max : t0.max' ht0_ne = a := le_antisymm
      (Finset.max'_le t0 ht0_ne a fun x hx ↦
        (Finset.mem_insert.mp hx).elim le_of_eq fun hxs ↦ (hs0'A0' x hxs a haA0').le)
      (Finset.le_max' t0 a (Finset.mem_insert_self a s0'))
    have hsub0_aux : ellentuckSet t0 B0 ⊆ ellentuckSet s0' A0' := fun Y hY ↦ by
      have hYm := (mem_ellentuckSet_iff_max_lt_min
        (InfSubNat.finsetLtInfSub_dropFinset A0' t0)).mp hY
      rw [mem_ellentuckSet_iff_max_lt_min hs0'A0']
      refine ⟨(Finset.coe_subset.mpr (Finset.subset_insert a s0')).trans hYm.1, fun x hxY ↦ ?_,
        fun x hxs y ⟨hyY, hys⟩ ↦ ?_⟩
      · rcases hYm.2.1 hxY with hxB0 | hxt0
        · exact Or.inl (A0'.dropFinset_subset t0 hxB0)
        · exact (Finset.mem_insert.mp hxt0).elim (fun hxa ↦ Or.inl (hxa ▸ haA0')) Or.inr
      · rcases hYm.2.1 hyY with hyB0 | hyt0
        · exact hs0'A0' x hxs y (A0'.dropFinset_subset t0 hyB0)
        · exact hs0'A0' x hxs y ((Finset.mem_insert.mp hyt0).resolve_right hys ▸ haA0')
    have hsub0 : ellentuckSet t0 B0 ⊆ ellentuckSet (s i0) (A i0) := hsub0_aux.trans hsub0'
    let t_new : CubeIdx d → Finset ℕ := fun m ↦ if m = i0 then t0 else if m = i1 then t1 else s m
    let B_new : CubeIdx d → InfSubNat :=
      fun m ↦ if m = i0 then B0 else if m = i1 then B1 else A m
    have htB_new : ∀ m, FinsetLtInfSub (t_new m) (B_new m) := fun m ↦ by
      dsimp only [t_new, B_new]
      split_ifs
      · exact InfSubNat.finsetLtInfSub_dropFinset A0' t0
      · exact InfSubNat.finsetLtInfSub_dropFinset (A i1) t1
      · exact hsA m
    refine ⟨Set.univ.pi fun m ↦ ellentuckSet (t_new m) (B_new m),
      mem_ellentuckCubes_iff.mpr (isEllentuckCube_iff.mpr ⟨t_new, B_new, htB_new, rfl⟩),
      fun f hf m _ ↦ ?_, Set.disjoint_left.mpr fun f hf hfS ↦ ?_⟩
    · by_cases hm0 : m = i0
      · subst hm0; exact hsub0 (by simpa [t_new, B_new] using hf i0 (mem_univ i0))
      · by_cases hm1 : m = i1
        · subst hm1; exact hsub1 (by simpa [t_new, B_new, hi01.symm] using hf i1 (mem_univ i1))
        · simpa [t_new, B_new, hm0, hm1] using hf m (mem_univ m)
    · have hf0 : f i0 ∈ ellentuckSet t0 B0 := by simpa [t_new, B_new] using hf i0 (mem_univ i0)
      have hf1 : f i1 ∈ ellentuckSet t1 B1 := by
        simpa [t_new, B_new, hi01.symm] using hf i1 (mem_univ i1)
      have he0 : (f i0).enum k = a :=
        (enum_eq_max_of_isNatInitialSegment hf0.1 ht0_card).trans ht0_max
      have he1 : (f i1).enum k = t1.max' ht1_ne :=
        enum_eq_max_of_isNatInitialSegment hf1.1 ht1_card
      have hlt_k : (f i0).enum k < (f i1).enum k := hfS k (le_max_left _ _)
      rw [he0, he1] at hlt_k
      exact (lt_asymm ha_gt hlt_k)
  have hdense_codense : ∀ V ∈ ellentuckCubes d,
      (V ∩ ⋃ n : ℕ, S n).Nonempty ∧ (V ∩ (⋃ n : ℕ, S n)ᶜ).Nonempty := by
    intro V hV
    rw [mem_ellentuckCubes_iff, isEllentuckCube_iff] at hV
    rcases hV with ⟨t, B, htB, rfl⟩
    obtain ⟨f, hfV, hf_lt⟩ := exists_mem_ellentuckSet_pi_enum_lt hi01 htB
    obtain ⟨g, hgV, hg_gt⟩ := exists_mem_ellentuckSet_pi_enum_lt hi01.symm htB
    refine ⟨⟨f, hfV, mem_iUnion.mpr ⟨(t i1).card, hf_lt⟩⟩, ⟨g, hgV, fun hgU ↦ ?_⟩⟩
    obtain ⟨n, hgn⟩ := mem_iUnion.mp hgU
    let j := max n (t i0).card
    exact lt_asymm (hgn j (le_max_left _ _)) (hg_gt j (le_max_right _ _))
  have hnotR : ¬ IsMarczewskiR (⋃ n : ℕ, S n) := by
    intro hU
    rw [isMarczewskiR_iff_subset_or_disjoint] at hU
    obtain ⟨Q, hQ, -, hsub | hdisj⟩ :=
      hU Set.univ (mem_ellentuckCubes_iff.mpr (isEllentuckCube_univ d))
    · obtain ⟨g, hgQ, hgC⟩ := (hdense_codense Q hQ).2
      exact hgC (hsub hgQ)
    · obtain ⟨f, hfQ, hfU⟩ := (hdense_codense Q hQ).1
      exact Set.disjoint_left.mp hdisj hfQ hfU
  exact ⟨S, fun n ↦ ⟨hS_closed n, hS_null n⟩, hdense_codense,
    fun hU_null ↦ hnotR hU_null.isMarczewskiBurstin, hnotR⟩

/-- Counterexample to countable union closure of literal `IsMarczewskiRNull` for $d \ge 2$. -/
theorem exists_isMarczewskiRNull_not_iUnion_of_two_le {d : ℕ∞} (hd : (2 : ℕ∞) ≤ d) :
    ∃ S : ℕ → Set (CubeIdx d → InfSubNat),
      (∀ n : ℕ, IsMarczewskiRNull (S n)) ∧
      (∀ V ∈ ellentuckCubes d, (V ∩ ⋃ n : ℕ, S n).Nonempty) ∧
      ¬ IsMarczewskiRNull (⋃ n : ℕ, S n) := by
  obtain ⟨S, hS, hdc, hnotNull, -⟩ := exists_isMarczewskiRNull_seq_dense_and_codense_of_two_le hd
  exact ⟨S, fun n ↦ (hS n).2, fun V hV ↦ (hdc V hV).1, hnotNull⟩

/-- Counterexample to countable union closure of literal `IsMarczewskiR` for $d \ge 2$. -/
theorem exists_isMarczewskiR_not_iUnion_of_two_le {d : ℕ∞} (hd : (2 : ℕ∞) ≤ d) :
    ∃ S : ℕ → Set (CubeIdx d → InfSubNat),
      (∀ n : ℕ, IsMarczewskiR (S n)) ∧
      (∀ V ∈ ellentuckCubes d, (V ∩ ⋃ n : ℕ, S n).Nonempty ∧ (V ∩ (⋃ n : ℕ, S n)ᶜ).Nonempty) ∧
      ¬ IsMarczewskiR (⋃ n : ℕ, S n) := by
  obtain ⟨S, hS, hdc, -, hnotR⟩ := exists_isMarczewskiRNull_seq_dense_and_codense_of_two_le hd
  exact ⟨S, fun n ↦ (hS n).2.isMarczewskiBurstin, hdc, hnotR⟩

/-- Counterexample showing `IsStemMarczewskiR` fails countable union closure for $d \ge 2$. -/
theorem exists_isStemMarczewskiR_not_iUnion_of_two_le {d : ℕ∞} (hd : (2 : ℕ∞) ≤ d) :
    ∃ S : ℕ → Set (CubeIdx d → InfSubNat),
      (∀ n : ℕ, IsStemMarczewskiR (S n)) ∧ ¬ IsStemMarczewskiR (⋃ n : ℕ, S n) := by
  classical
  let i0 : CubeIdx d := ⟨0, lt_of_lt_of_le (by decide : (0 : ℕ∞) < 2) hd⟩
  let i1 : CubeIdx d := ⟨1, lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hd⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by simpa [i0, i1] using congrArg Subtype.val h
  let S : ℕ → Set (CubeIdx d → InfSubNat) := fun n ↦ {f | (f i0).min ≤ n ∧ n < (f i1).min}
  have hS : ∀ n : ℕ, IsStemMarczewskiR (S n) := by
    intro n
    rw [isStemMarczewskiR_iff]
    intro s A hsA
    by_cases h0 : ∃ a ∈ s i0, a ≤ n
    · obtain ⟨a, ha, han⟩ := h0
      by_cases h1 : ∃ b ∈ s i1, b ≤ n
      · obtain ⟨b, hb, hbn⟩ := h1
        refine ⟨A, fun _ ↦ Subset.rfl, Or.inr (Set.disjoint_left.mpr fun f hf hfS ↦ ?_)⟩
        have hb_mem : b ∈ f i1 := (hf i1 (mem_univ i1)).1.subset hb
        have hmin1 : (f i1).min ≤ n := ((f i1).min_le hb_mem).trans hbn
        exact not_lt_of_ge hmin1 hfS.2
      · refine ⟨Function.update A i1 ((A i1).dropUpTo n), fun m ↦ ?_, Or.inl fun f hf ↦ ?_⟩
        · rcases eq_or_ne m i1 with rfl | hne
          · simpa using (A i1).dropUpTo_subset n
          · simp [hne]
        · have ha_mem : a ∈ f i0 := (hf i0 (mem_univ i0)).1.subset ha
          have hmin0 : (f i0).min ≤ n := ((f i0).min_le ha_mem).trans han
          have hf1 := (mem_ellentuckSet_iff_max_lt_min
            ((hsA i1).mono_right ((A i1).dropUpTo_subset n))).mp
              (by simpa using hf i1 (mem_univ i1))
          have hmin1 : n < (f i1).min := by
            rcases hf1.2.1 (f i1).min_mem with hB | hs1
            · exact (InfSubNat.mem_dropUpTo_iff.mp hB).2
            · exact lt_of_not_ge fun hle ↦ h1 ⟨(f i1).min, hs1, hle⟩
          exact ⟨hmin0, hmin1⟩
    · refine ⟨Function.update A i0 ((A i0).dropUpTo n), fun m ↦ ?_,
        Or.inr (Set.disjoint_left.mpr fun f hf hfS ↦ ?_)⟩
      · rcases eq_or_ne m i0 with rfl | hne
        · simpa using (A i0).dropUpTo_subset n
        · simp [hne]
      · have hf0 := (mem_ellentuckSet_iff_max_lt_min
          ((hsA i0).mono_right ((A i0).dropUpTo_subset n))).mp
            (by simpa using hf i0 (mem_univ i0))
        have hmin0 : n < (f i0).min := by
          rcases hf0.2.1 (f i0).min_mem with hB | hs0
          · exact (InfSubNat.mem_dropUpTo_iff.mp hB).2
          · exact lt_of_not_ge fun hle ↦ h0 ⟨(f i0).min, hs0, hle⟩
        exact not_lt_of_ge hfS.1 hmin0
  refine ⟨S, hS, fun hU ↦ ?_⟩
  rw [isStemMarczewskiR_iff] at hU
  obtain ⟨B, -, hsub | hdisj⟩ := hU (fun _ ↦ ∅) (fun _ ↦ InfSubNat.univ)
    (fun _ ↦ finsetLtInfSub_empty _)
  · let f : CubeIdx d → InfSubNat :=
      fun m ↦ if m = i0 then (B i0).dropUpTo (B i1).min else B m
    have hf_mem : f ∈ Set.univ.pi fun m ↦ ellentuckSet ∅ (B m) := fun m _ ↦ by
      dsimp only
      rw [ellentuckSet_empty, mem_infSubCube_iff]
      by_cases hm0 : m = i0
      · subst hm0; simpa [f] using (B i0).dropUpTo_subset (B i1).min
      · simp [f, hm0]
    obtain ⟨n, hfn⟩ := mem_iUnion.mp (hsub hf_mem)
    have hf0 : f i0 = (B i0).dropUpTo (B i1).min := by simp [f]
    have hf1 : f i1 = B i1 := by simp [f, hi01.symm]
    have hgt : (B i1).min < (f i0).min :=
      (InfSubNat.mem_dropUpTo_iff.mp (hf0 ▸ (f i0).min_mem)).2
    have hlt : (f i0).min < (B i1).min := hf1 ▸ lt_of_le_of_lt hfn.1 hfn.2
    exact lt_asymm hgt hlt
  · let g : CubeIdx d → InfSubNat :=
      fun m ↦ if m = i1 then (B i1).dropUpTo (B i0).min else B m
    have hg_mem : g ∈ Set.univ.pi fun m ↦ ellentuckSet ∅ (B m) := fun m _ ↦ by
      dsimp only
      rw [ellentuckSet_empty, mem_infSubCube_iff]
      by_cases hm1 : m = i1
      · subst hm1; simpa [g] using (B i1).dropUpTo_subset (B i0).min
      · simp [g, hm1]
    have hg0 : g i0 = B i0 := by simp [g, hi01]
    have hg1 : g i1 = (B i1).dropUpTo (B i0).min := by simp [g]
    have hlt : (g i0).min < (g i1).min := by
      rw [hg0]
      exact (InfSubNat.mem_dropUpTo_iff.mp (hg1 ▸ (g i1).min_mem)).2
    exact Set.disjoint_left.mp hdisj hg_mem (mem_iUnion.mpr ⟨(g i0).min, le_rfl, hlt⟩)

end HigherDimCounterexamples

end Papers.arxiv_2506_06458
