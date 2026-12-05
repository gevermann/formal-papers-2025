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

public import Papers.arxiv_2506_06458.SigmaIdealClosure

/-!
# Silver $d$-Cube Fusion and $\sigma$-Closure of $v^d$ and $v^d_0$

This module formalizes stagewise Silver $d$-cube fusion (`silverCube_fusion`) and the resulting
$\sigma$-algebra and $\sigma$-ideal closure of $v^d$ (`IsMarczewskiV`) and $v^d_0$
(`IsMarczewskiVNull`) from Section 2 of Hołubowski and Kusiński (`arXiv:2506.06458v2`).

## Main declarations

- `Papers.arxiv_2506_06458.silverCube_fusion`,
  `Papers.arxiv_2506_06458.exists_silverCube_subset_disjoint_iUnion`
- `Papers.arxiv_2506_06458.IsMarczewskiVNull.subcubes_iUnion`,
  `Papers.arxiv_2506_06458.IsMarczewskiVNull.iUnion`,
  `Papers.arxiv_2506_06458.IsMarczewskiV.iUnion`,
  `Papers.arxiv_2506_06458.IsMarczewskiV.iInter`,
  `Papers.arxiv_2506_06458.marczewskiVMeasurableSpace`

## Source correspondence

In `continuous_reductions_v2.tex` (`arXiv:2506.06458v2`):
- Section 2 (Proposition at L267–269 and proof L270–338):
  `silverCube_fusion`, `exists_silverCube_subset_disjoint_iUnion`,
  `IsMarczewskiVNull.iUnion`, `IsMarczewskiV.iUnion`, `IsMarczewskiV.iInter`,
  `marczewskiVMeasurableSpace`.

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2506_06458

open Set Filter Function Topology Descriptive

section SilverCubeSigmaClosure

private def silverSliceFactor {d : ℕ∞} {n : ℕ} (D : CubeIdx d → Set ℕ)
    (h : CubeIdx d → ℕ → Bool) (I : CubeIdx d → Finset ℕ)
    (α : ∀ m : {m : CubeIdx d // m.1 ≤ n}, I m.1 → Bool) (m : CubeIdx d) : Set (ℕ → Bool) :=
  if hm : m.1 ≤ n then
    silverCylinder (D m ∪ ↑(I m))
      (fun k ↦ if hk : k ∈ I m then α ⟨m, hm⟩ ⟨k, hk⟩ else h m k)
  else
    silverCylinder (D m) (h m)

private def silverSliceCube {d : ℕ∞} {n : ℕ} (D : CubeIdx d → Set ℕ)
    (h : CubeIdx d → ℕ → Bool) (I : CubeIdx d → Finset ℕ)
    (α : ∀ m : {m : CubeIdx d // m.1 ≤ n}, I m.1 → Bool) :
    Set (CubeIdx d → (ℕ → Bool)) :=
  Set.univ.pi (silverSliceFactor D h I α)

private lemma silverSliceCube_mem_silverCubes {d : ℕ∞} {n : ℕ}
    {D : CubeIdx d → Set ℕ} (hD : ∀ m, (D m)ᶜ.Infinite)
    (h : CubeIdx d → ℕ → Bool) (I : CubeIdx d → Finset ℕ)
    (α : ∀ m : {m : CubeIdx d // m.1 ≤ n}, I m.1 → Bool) :
    silverSliceCube D h I α ∈ silverCubes d := by
  classical
  rw [mem_silverCubes_iff, isSilverCube_iff]
  refine ⟨fun m ↦ if m.1 ≤ n then D m ∪ ↑(I m) else D m,
    fun m k ↦ if hm : m.1 ≤ n then (if hk : k ∈ I m then α ⟨m, hm⟩ ⟨k, hk⟩ else h m k) else h m k,
    fun m ↦ ?_, ?_⟩
  · by_cases hm : m.1 ≤ n
    · simp only [hm, ↓reduceIte, compl_union]
      exact (hD m).sdiff (I m).finite_toSet
    · simp [hm, hD m]
  · ext x
    simp only [silverSliceCube, silverSliceFactor, mem_univ_pi]
    refine forall_congr' fun m ↦ ?_
    by_cases hm : m.1 ≤ n <;> simp [hm]

private lemma silverSliceFactor_subset_cylinder {d : ℕ∞} {n : ℕ}
    {D : CubeIdx d → Set ℕ} {h : CubeIdx d → ℕ → Bool} {I : CubeIdx d → Finset ℕ}
    (hdisj : ∀ m, Disjoint (↑(I m) : Set ℕ) (D m))
    (α : ∀ m : {m : CubeIdx d // m.1 ≤ n}, I m.1 → Bool) (m : CubeIdx d) :
    silverSliceFactor D h I α m ⊆ silverCylinder (D m) (h m) := by
  by_cases hm : m.1 ≤ n
  · simp only [silverSliceFactor, hm, ↓reduceDIte]
    rw [silverCylinder_subset_iff]
    refine ⟨subset_union_left, fun k hk ↦ ?_⟩
    have hkI : k ∉ I m := Set.disjoint_right.mp (hdisj m) hk
    simp [hkI]
  · simp [silverSliceFactor, hm]

private lemma silverStageRefineList {d : ℕ∞} {n : ℕ}
    {D₀ : CubeIdx d → Set ℕ} {h₀ : CubeIdx d → ℕ → Bool}
    {I : CubeIdx d → Finset ℕ} (hI_empty : ∀ m, ¬ m.1 ≤ n → I m = ∅)
    {Φ : Set (CubeIdx d → (ℕ → Bool)) → Prop}
    (hΦ_mono : ∀ {U V}, V ⊆ U → Φ U → Φ V)
    (hΦ_dense : ∀ U ∈ silverCubes d,
      U ⊆ Set.univ.pi (fun m ↦ silverCylinder (D₀ m) (h₀ m)) →
      ∃ V ∈ silverCubes d, V ⊆ U ∧ Φ V)
    (D_cur : CubeIdx d → Set ℕ) (h_cur : CubeIdx d → ℕ → Bool)
    (hD_cur : ∀ m, (D_cur m)ᶜ.Infinite ∧ Disjoint (↑(I m) : Set ℕ) (D_cur m) ∧
      silverCylinder (D_cur m) (h_cur m) ⊆ silverCylinder (D₀ m) (h₀ m))
    (l : List (∀ m : {m : CubeIdx d // m.1 ≤ n}, I m.1 → Bool)) :
    ∃ (D' : CubeIdx d → Set ℕ) (h' : CubeIdx d → ℕ → Bool),
      (∀ m, (D' m)ᶜ.Infinite ∧ Disjoint (↑(I m) : Set ℕ) (D' m) ∧
        silverCylinder (D' m) (h' m) ⊆ silverCylinder (D_cur m) (h_cur m)) ∧
      ∀ α ∈ l, Φ (silverSliceCube D' h' I α) := by
  classical
  induction l with
  | nil =>
    exact ⟨D_cur, h_cur, fun m ↦ ⟨(hD_cur m).1, (hD_cur m).2.1, Subset.rfl⟩,
      fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons α₀ l ih =>
    obtain ⟨D₁, h₁, hD₁, hl⟩ := ih
    let U := silverSliceCube D₁ h₁ I α₀
    have hU_mem : U ∈ silverCubes d :=
      silverSliceCube_mem_silverCubes (fun m ↦ (hD₁ m).1) h₁ I α₀
    have hU_sub : U ⊆ Set.univ.pi (fun m ↦ silverCylinder (D₀ m) (h₀ m)) := fun x hx m _ ↦
      (hD_cur m).2.2 ((hD₁ m).2.2
        (silverSliceFactor_subset_cylinder (fun k ↦ (hD₁ k).2.1) α₀ m (hx m (mem_univ m))))
    obtain ⟨V, hV_mem, hVU, hΦV⟩ := hΦ_dense U hU_mem hU_sub
    rw [mem_silverCubes_iff, isSilverCube_iff] at hV_mem
    rcases hV_mem with ⟨D₂, h₂, hD₂_inf, rfl⟩
    have hfac_sub : ∀ m, silverCylinder (D₂ m) (h₂ m) ⊆ silverSliceFactor D₁ h₁ I α₀ m := by
      intro m y hy
      have hmem : Function.update h₂ m y ∈ Set.univ.pi (fun k ↦ silverCylinder (D₂ k) (h₂ k)) :=
        fun k _ ↦ by
          rcases eq_or_ne k m with rfl | hne
          · simpa using hy
          · simp [hne, mem_silverCylinder_iff]
      simpa [U, silverSliceCube] using hVU hmem m (mem_univ m)
    let D₃ : CubeIdx d → Set ℕ := fun m ↦ D₂ m \ ↑(I m)
    have hcyl_sub : ∀ m, silverCylinder (D₃ m) (h₂ m) ⊆ silverCylinder (D₁ m) (h₁ m) := by
      intro m
      rw [silverCylinder_subset_iff]
      by_cases hm : m.1 ≤ n
      · have hs := hfac_sub m
        simp only [silverSliceFactor, hm, ↓reduceDIte, silverCylinder_subset_iff] at hs
        refine ⟨fun k hk ↦ ⟨hs.1 (Or.inl hk), Set.disjoint_right.mp (hD₁ m).2.1 hk⟩,
          fun k hk ↦ ?_⟩
        have hkI : k ∉ I m := Set.disjoint_right.mp (hD₁ m).2.1 hk
        simpa [hkI] using hs.2 k (Or.inl hk)
      · have hs := hfac_sub m
        simp only [silverSliceFactor, hm, ↓reduceDIte, silverCylinder_subset_iff] at hs
        refine ⟨fun k hk ↦ ⟨hs.1 hk, by simp [hI_empty m hm]⟩, hs.2⟩
    have hslice_eq : silverSliceCube D₃ h₂ I α₀ =
        Set.univ.pi (fun m ↦ silverCylinder (D₂ m) (h₂ m)) := by
      ext x
      simp only [silverSliceCube, mem_univ_pi]
      refine forall_congr' fun m ↦ ?_
      by_cases hm : m.1 ≤ n
      · have hs := hfac_sub m
        simp only [silverSliceFactor, hm, ↓reduceDIte, silverCylinder_subset_iff] at hs ⊢
        have hdom_eq : D₃ m ∪ ↑(I m) = D₂ m :=
          sdiff_union_of_subset (subset_union_right.trans hs.1)
        simp only [mem_silverCylinder_iff, hdom_eq]
        refine forall₂_congr fun k hkD₂ ↦ ?_
        by_cases hkI : k ∈ I m
        · have hα := hs.2 k (Or.inr hkI)
          simp [hkI, hα]
        · simp [hkI]
      · simp [silverSliceFactor, hm, D₃, hI_empty m hm]
    have hslice_mono : ∀ β : ∀ m : {m : CubeIdx d // m.1 ≤ n}, I m.1 → Bool,
        silverSliceCube D₃ h₂ I β ⊆ silverSliceCube D₁ h₁ I β := by
      intro β x hx m _
      have hsub_m := silverCylinder_subset_iff.mp (hcyl_sub m)
      have hx' : x m ∈ silverSliceFactor D₃ h₂ I β m := hx m (mem_univ m)
      change x m ∈ silverSliceFactor D₁ h₁ I β m
      by_cases hm : m.1 ≤ n
      · simp only [silverSliceFactor, hm, ↓reduceDIte, mem_silverCylinder_iff] at hx' ⊢
        rintro k (hkD₁ | hkI)
        · have hkI' : k ∉ I m := Set.disjoint_right.mp (hD₁ m).2.1 hkD₁
          have hval := hx' k (Or.inl (hsub_m.1 hkD₁))
          simp only [hkI', ↓reduceDIte] at hval ⊢
          exact hval.trans (hsub_m.2 k hkD₁)
        · have hkI' : k ∈ I m := Finset.mem_coe.mp hkI
          simpa [hkI'] using hx' k (Or.inr hkI)
      · simp only [silverSliceFactor, hm, ↓reduceDIte] at hx' ⊢
        exact hcyl_sub m hx'
    refine ⟨D₃, h₂, fun m ↦ ⟨(hD₂_inf m).mono (compl_subset_compl.mpr sdiff_subset),
      disjoint_sdiff_self_right, (hcyl_sub m).trans (hD₁ m).2.2⟩, fun β hβ ↦ ?_⟩
    rcases List.mem_cons.mp hβ with rfl | hβl
    · exact hslice_eq ▸ hΦV
    · exact hΦ_mono (hslice_mono β) (hl β hβl)

private structure SilverFusionState (d : ℕ∞) (D₀ : CubeIdx d → Set ℕ)
    (h₀ : CubeIdx d → ℕ → Bool) (n : ℕ) where
  D : CubeIdx d → Set ℕ
  h : CubeIdx d → ℕ → Bool
  I : CubeIdx d → Finset ℕ
  hD_inf : ∀ m, (D m)ᶜ.Infinite
  hdisj : ∀ m, Disjoint (↑(I m) : Set ℕ) (D m)
  hI_empty : ∀ m, ¬ m.1 ≤ n → I m = ∅
  hsub₀ : ∀ m, silverCylinder (D m) (h m) ⊆ silverCylinder (D₀ m) (h₀ m)

/-- **Silver $d$-cube fusion**: given a Silver $d$-cube $P \subseteq (2^\omega)^d$ and a sequence of
downward-closed properties $\Phi_n$ each dense in Silver subcubes of $P$, there exists a Silver
$d$-cube $Q \subseteq P$ which at every stage $n$ is covered by a finite pairwise-disjoint family of
closed Silver subcubes satisfying $\Phi_n$. -/
theorem silverCube_fusion {d : ℕ∞} {P : Set (CubeIdx d → (ℕ → Bool))} (hP : P ∈ silverCubes d)
    {Φ : ℕ → Set (CubeIdx d → (ℕ → Bool)) → Prop}
    (hΦ_mono : ∀ n {U V}, V ⊆ U → Φ n U → Φ n V)
    (hΦ_dense : ∀ n U, U ∈ silverCubes d → U ⊆ P → ∃ V ∈ silverCubes d, V ⊆ U ∧ Φ n V) :
    ∃ Q ∈ silverCubes d, Q ⊆ P ∧
      ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set (CubeIdx d → (ℕ → Bool))),
        (∀ i, U i ∈ silverCubes d ∧ U i ⊆ P ∧ IsClosed (U i) ∧ Φ n (U i)) ∧
        Pairwise (Disjoint on U) ∧ Q ⊆ ⋃ i, U i := by
  classical
  rw [mem_silverCubes_iff, isSilverCube_iff] at hP
  rcases hP with ⟨D₀, h₀, hD₀_inf, rfl⟩
  choose i0_init hi0_init using fun m ↦ (hD₀_inf m).nonempty
  let state0 : SilverFusionState d D₀ h₀ 0 :=
    { D := D₀
      h := h₀
      I := fun m ↦ if m.1 ≤ 0 then {i0_init m} else ∅
      hD_inf := hD₀_inf
      hdisj := fun m ↦ by
        by_cases hm : m.1 ≤ 0
        · simp only [hm, ↓reduceIte, Finset.coe_singleton, disjoint_singleton_left]
          exact hi0_init m
        · simp [hm]
      hI_empty := fun m hm ↦ by simp [hm]
      hsub₀ := fun _ ↦ Subset.rfl }
  have hstep : ∀ (n : ℕ) (st : SilverFusionState d D₀ h₀ n),
      ∃ st' : SilverFusionState d D₀ h₀ (n + 1),
        (∀ m, silverCylinder (st'.D m) (st'.h m) ⊆ silverCylinder (st.D m) (st.h m)) ∧
        (∀ m, st.I m ⊆ st'.I m) ∧
        (∀ m, m.1 ≤ n + 1 → (st'.I m).card = (st.I m).card + 1) ∧
        ∀ α : ∀ m : {m : CubeIdx d // m.1 ≤ n}, st.I m.1 → Bool,
          Φ n (silverSliceCube st'.D st'.h st.I α) := by
    intro n st
    let _ : Fintype {m : CubeIdx d // m.1 ≤ n} := fintypeActiveLe d n
    let Assign := ∀ m : {m : CubeIdx d // m.1 ≤ n}, st.I m.1 → Bool
    obtain ⟨D', h', hDh', hΦ_list⟩ :=
      silverStageRefineList st.hI_empty (hΦ_mono n) (hΦ_dense n) st.D st.h
        (fun m ↦ ⟨st.hD_inf m, st.hdisj m, st.hsub₀ m⟩)
        (Finset.univ : Finset Assign).toList
    choose inew hinew using fun m : CubeIdx d ↦
      (((hDh' m).1.sdiff (st.I m).finite_toSet).nonempty)
    let Inext : CubeIdx d → Finset ℕ := fun m ↦
      if m.1 ≤ n + 1 then insert (inew m) (st.I m) else ∅
    refine ⟨{
      D := D'
      h := h'
      I := Inext
      hD_inf := fun m ↦ (hDh' m).1
      hdisj := fun m ↦ by
        by_cases hm : m.1 ≤ n + 1
        · simp only [Inext, hm, ↓reduceIte, Finset.coe_insert, disjoint_insert_left]
          exact ⟨(hinew m).1, (hDh' m).2.1⟩
        · simp [Inext, hm]
      hI_empty := fun m hm ↦ by simp [Inext, hm]
      hsub₀ := fun m ↦ ((hDh' m).2.2).trans (st.hsub₀ m)
    }, fun m ↦ (hDh' m).2.2, fun m ↦ ?_, fun m hm ↦ ?_,
      fun α ↦ hΦ_list α (Finset.mem_toList.mpr (Finset.mem_univ α))⟩
    · by_cases hm' : m.1 ≤ n + 1
      · simp [Inext, hm', Finset.subset_insert]
      · have hm : ¬ m.1 ≤ n := fun h ↦ hm' (Nat.le_succ_of_le h)
        simp [Inext, hm', st.hI_empty m hm]
    · have hnotMem : inew m ∉ st.I m := (hinew m).2
      simp [Inext, hm, Finset.card_insert_of_notMem hnotMem]
  choose nextState hcyl_step hI_mono_step hI_card_step hΦ_stage using hstep
  let st : ∀ n : ℕ, SilverFusionState d D₀ h₀ n :=
    fun n ↦ Nat.rec state0 (fun k s ↦ nextState k s) n
  have hst_succ : ∀ k : ℕ, st (k + 1) = nextState k (st k) := fun _ ↦ rfl
  have hcyl_antitone : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → ∀ m,
      silverCylinder ((st n₂).D m) ((st n₂).h m) ⊆
        silverCylinder ((st n₁).D m) ((st n₁).h m) := by
    intro n₁ n₂ hle m
    induction hle with
    | refl => exact Subset.rfl
    | step _ ih => exact (hcyl_step _ (st _) m).trans ih
  have hI_mono : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → ∀ m, (st n₁).I m ⊆ (st n₂).I m := by
    intro n₁ n₂ hle m
    induction hle with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (hI_mono_step _ (st _) m)
  have hI_card_ge : ∀ (m : CubeIdx d) (k : ℕ), k + 1 ≤ ((st (m.1 + k)).I m).card := by
    intro m k
    induction k with
    | zero =>
      cases hm0 : m.1 with
      | zero =>
        change 1 ≤ (state0.I m).card
        simp [state0, hm0]
      | succ r =>
        have hcard := hI_card_step r (st r) m (by omega)
        change 1 ≤ ((st (r + 1)).I m).card
        rw [hst_succ r, hcard]
        omega
    | succ k ih =>
      have hcard := hI_card_step (m.1 + k) (st (m.1 + k)) m (by omega)
      rw [← hst_succ (m.1 + k)] at hcard
      change k + 2 ≤ ((st (m.1 + k + 1)).I m).card
      omega
  let D_inf : CubeIdx d → Set ℕ := fun m ↦ ⋃ n : ℕ, (st n).D m
  let h_inf : CubeIdx d → ℕ → Bool := fun m k ↦
    if hk : k ∈ D_inf m then (st (Classical.choose (mem_iUnion.mp hk))).h m k else false
  have hD_inf_coinf : ∀ m, (D_inf m)ᶜ.Infinite := by
    intro m
    let I_union : Set ℕ := ⋃ n : ℕ, ((st n).I m : Set ℕ)
    have hI_inf : I_union.Infinite := by
      intro hfin
      let k : ℕ := hfin.toFinset.card
      have hsub : (st (m.1 + k)).I m ⊆ hfin.toFinset := fun x hx ↦
        hfin.mem_toFinset.mpr (mem_iUnion.mpr ⟨m.1 + k, hx⟩)
      have hle : ((st (m.1 + k)).I m).card ≤ k := Finset.card_le_card hsub
      exact absurd (hI_card_ge m k) (by omega)
    refine hI_inf.mono fun x hx hxD ↦ ?_
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp hx
    obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp hxD
    let N : ℕ := max n₁ n₂
    have hxI : x ∈ (st N).I m := hI_mono (le_max_left n₁ n₂) m hn₁
    have hxDN : x ∈ (st N).D m :=
      (silverCylinder_subset_iff.mp (hcyl_antitone (le_max_right n₁ n₂) m)).1 hn₂
    exact Set.disjoint_left.mp ((st N).hdisj m) hxI hxDN
  have hcyl_inf_subset : ∀ n m,
      silverCylinder (D_inf m) (h_inf m) ⊆ silverCylinder ((st n).D m) ((st n).h m) := by
    intro n m
    rw [silverCylinder_subset_iff]
    refine ⟨subset_iUnion (fun k ↦ (st k).D m) n, fun k hk ↦ ?_⟩
    have hk_inf : k ∈ D_inf m := mem_iUnion.mpr ⟨n, hk⟩
    let n₀ := Classical.choose (mem_iUnion.mp hk_inf)
    have hkn₀ : k ∈ (st n₀).D m := Classical.choose_spec (mem_iUnion.mp hk_inf)
    simp only [h_inf, hk_inf, ↓reduceDIte]
    rcases le_total n₀ n with hle | hle
    · exact ((silverCylinder_subset_iff.mp (hcyl_antitone hle m)).2 k hkn₀).symm
    · exact (silverCylinder_subset_iff.mp (hcyl_antitone hle m)).2 k hk
  let Q_cube : Set (CubeIdx d → (ℕ → Bool)) :=
    Set.univ.pi fun m ↦ silverCylinder (D_inf m) (h_inf m)
  have hQ_silver : Q_cube ∈ silverCubes d :=
    mem_silverCubes_iff.mpr (isSilverCube_iff.mpr ⟨D_inf, h_inf, hD_inf_coinf, rfl⟩)
  have hQ_sub : Q_cube ⊆ Set.univ.pi (fun m ↦ silverCylinder (D₀ m) (h₀ m)) :=
    fun x hx m _ ↦ hcyl_inf_subset 0 m (hx m (mem_univ m))
  refine ⟨Q_cube, hQ_silver, hQ_sub, fun n ↦ ?_⟩
  let _ : Fintype {m : CubeIdx d // m.1 ≤ n} := fintypeActiveLe d n
  let ι := ∀ m : {m : CubeIdx d // m.1 ≤ n}, (st n).I m.1 → Bool
  let U : ι → Set (CubeIdx d → (ℕ → Bool)) :=
    silverSliceCube (st (n + 1)).D (st (n + 1)).h (st n).I
  refine ⟨ι, inferInstance, U, fun α ↦ ?_, fun α₁ α₂ hne ↦ ?_, fun x hx ↦ ?_⟩
  · have hU_mem : U α ∈ silverCubes d :=
      silverSliceCube_mem_silverCubes (st (n + 1)).hD_inf (st (n + 1)).h (st n).I α
    have hdisj_In : ∀ m, Disjoint (↑((st n).I m) : Set ℕ) ((st (n + 1)).D m) := fun m ↦
      ((st (n + 1)).hdisj m).mono_left (Finset.coe_subset.mpr (hI_mono_step n (st n) m))
    have hU_sub : U α ⊆ Set.univ.pi (fun m ↦ silverCylinder (D₀ m) (h₀ m)) := fun y hy m _ ↦
      ((st (n + 1)).hsub₀ m)
        (silverSliceFactor_subset_cylinder hdisj_In α m (hy m (mem_univ m)))
    exact ⟨hU_mem, hU_sub, (mem_silverCubes_iff.mp hU_mem).isClosed, hΦ_stage n (st n) α⟩
  · obtain ⟨⟨m, hm⟩, hm_ne⟩ : ∃ m : {m : CubeIdx d // m.1 ≤ n}, α₁ m ≠ α₂ m :=
      not_forall.mp (hne ∘ funext)
    obtain ⟨⟨k, hkI⟩, hk_ne⟩ : ∃ k : (st n).I m, α₁ ⟨m, hm⟩ k ≠ α₂ ⟨m, hm⟩ k :=
      not_forall.mp (hm_ne ∘ funext)
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    have h1 : y m ∈ silverSliceFactor (st (n + 1)).D (st (n + 1)).h (st n).I α₁ m :=
      hy₁ m (mem_univ m)
    have h2 : y m ∈ silverSliceFactor (st (n + 1)).D (st (n + 1)).h (st n).I α₂ m :=
      hy₂ m (mem_univ m)
    simp only [silverSliceFactor, hm, ↓reduceDIte, mem_silverCylinder_iff] at h1 h2
    have hv1 := h1 k (Or.inr hkI)
    have hv2 := h2 k (Or.inr hkI)
    simp only [hkI, ↓reduceDIte] at hv1 hv2
    exact hk_ne (hv1.symm.trans hv2)
  · let α : ι := fun m i ↦ x m.1 i.1
    refine mem_iUnion.mpr ⟨α, fun m _ ↦ ?_⟩
    have hx_cyl : x m ∈ silverCylinder ((st (n + 1)).D m) ((st (n + 1)).h m) :=
      hcyl_inf_subset (n + 1) m (hx m (mem_univ m))
    by_cases hm : m.1 ≤ n
    · change x m ∈ silverSliceFactor (st (n + 1)).D (st (n + 1)).h (st n).I α m
      simp only [silverSliceFactor, hm, ↓reduceDIte, mem_silverCylinder_iff]
      rintro k (hkD | hkI)
      · have hk_notI : k ∉ (st n).I m := fun hk_in ↦
          Set.disjoint_left.mp ((st (n + 1)).hdisj m)
            (hI_mono_step n (st n) m hk_in) hkD
        simpa [hk_notI] using mem_silverCylinder_iff.mp hx_cyl k hkD
      · have hkI' : k ∈ (st n).I m := Finset.mem_coe.mp hkI
        simp [hkI', α]
    · change x m ∈ silverSliceFactor (st (n + 1)).D (st (n + 1)).h (st n).I α m
      simpa [silverSliceFactor, hm] using hx_cyl

/-- Relative countable avoidance for Silver $d$-cubes: inside any Silver $d$-cube $P$, a countable
family of sets each null relative to Silver subcubes of $P$ is simultaneously avoided by a Silver
subcube $Q \subseteq P$. -/
theorem exists_silverCube_subset_disjoint_iUnion {d : ℕ∞}
    {P : Set (CubeIdx d → (ℕ → Bool))} (hP : P ∈ silverCubes d)
    {A : ℕ → Set (CubeIdx d → (ℕ → Bool))}
    (hA : ∀ n : ℕ, IsMarczewskiBurstinNull {Q ∈ silverCubes d | Q ⊆ P} (A n)) :
    ∃ Q ∈ silverCubes d, Q ⊆ P ∧ Disjoint Q (⋃ n, A n) := by
  obtain ⟨Q, hQ, hQP, hcov⟩ := silverCube_fusion hP
    (Φ := fun n U ↦ Disjoint U (A n))
    (fun _ _ _ hVU hU ↦ hU.mono_left hVU)
    (fun n U hU hUP ↦ (isMarczewskiBurstinNull_subcubes_iff.mp (hA n)) U hU hUP)
  refine ⟨Q, hQ, hQP, disjoint_iUnion_right.mpr fun n ↦ ?_⟩
  obtain ⟨ι, _, U, hU, -, hQcov⟩ := hcov n
  exact (disjoint_iUnion_left.mpr fun i ↦ (hU i).2.2.2).mono_left hQcov

/-- Relative countable union closure of `IsMarczewskiBurstinNull` inside subcubes of a Silver
$d$-cube $P$. -/
theorem IsMarczewskiVNull.subcubes_iUnion {d : ℕ∞}
    {P : Set (CubeIdx d → (ℕ → Bool))} {A : ℕ → Set (CubeIdx d → (ℕ → Bool))}
    (hA : ∀ n : ℕ, IsMarczewskiBurstinNull {Q ∈ silverCubes d | Q ⊆ P} (A n)) :
    IsMarczewskiBurstinNull {Q ∈ silverCubes d | Q ⊆ P} (⋃ n, A n) :=
  isMarczewskiBurstinNull_subcubes_iUnion_of_rel_avoid
    (fun _ hQ _ ↦ exists_silverCube_subset_disjoint_iUnion hQ) hA

/-- The nowhere $(v^d)$-ideal `IsMarczewskiVNull` is closed under countable unions. -/
theorem IsMarczewskiVNull.iUnion {d : ℕ∞} {A : ℕ → Set (CubeIdx d → (ℕ → Bool))}
    (hA : ∀ n : ℕ, IsMarczewskiVNull (A n)) :
    IsMarczewskiVNull (⋃ n, A n) :=
  isMarczewskiBurstinNull_iUnion_of_rel_avoid
    (fun _ hP _ ↦ exists_silverCube_subset_disjoint_iUnion hP) hA

/-- Countable bounded union closure for `IsMarczewskiVNull`. -/
theorem IsMarczewskiVNull.biUnion_countable {d : ℕ∞} {ι : Type*} {s : Set ι} (hs : s.Countable)
    {A : ι → Set (CubeIdx d → (ℕ → Bool))} (hA : ∀ i ∈ s, IsMarczewskiVNull (A i)) :
    IsMarczewskiVNull (⋃ i ∈ s, A i) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using isMarczewskiBurstinNull_empty (silverCubes d)
  · obtain ⟨f, rfl⟩ := hs.exists_eq_range hne
    rw [biUnion_range]
    exact IsMarczewskiVNull.iUnion fun n ↦ hA (f n) (mem_range_self n)

/-- The $(v^d)$-algebra `IsMarczewskiV` is closed under countable unions. -/
theorem IsMarczewskiV.iUnion {d : ℕ∞} {A : ℕ → Set (CubeIdx d → (ℕ → Bool))}
    (hA : ∀ n : ℕ, IsMarczewskiV (A n)) :
    IsMarczewskiV (⋃ n, A n) :=
  isMarczewskiBurstin_iUnion_of_rel_avoid
    (fun _ hP _ ↦ exists_silverCube_subset_disjoint_iUnion hP) hA

/-- Countable bounded union closure for `IsMarczewskiV`. -/
theorem IsMarczewskiV.biUnion_countable {d : ℕ∞} {ι : Type*} {s : Set ι} (hs : s.Countable)
    {A : ι → Set (CubeIdx d → (ℕ → Bool))} (hA : ∀ i ∈ s, IsMarczewskiV (A i)) :
    IsMarczewskiV (⋃ i ∈ s, A i) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using isMarczewskiBurstin_empty (silverCubes d)
  · obtain ⟨f, rfl⟩ := hs.exists_eq_range hne
    rw [biUnion_range]
    exact IsMarczewskiV.iUnion fun n ↦ hA (f n) (mem_range_self n)

/-- The $(v^d)$-algebra `IsMarczewskiV` is closed under countable intersections. -/
theorem IsMarczewskiV.iInter {d : ℕ∞} {A : ℕ → Set (CubeIdx d → (ℕ → Bool))}
    (hA : ∀ n : ℕ, IsMarczewskiV (A n)) :
    IsMarczewskiV (⋂ n, A n) :=
  isMarczewskiBurstin_iInter_of_iUnion (fun _ ↦ IsMarczewskiV.iUnion) hA

/-- Bundled `MeasurableSpace` structure on $(2^\omega)^d$ whose measurable sets are
`IsMarczewskiV`. -/
@[instance_reducible]
def marczewskiVMeasurableSpace (d : ℕ∞) : MeasurableSpace (CubeIdx d → (ℕ → Bool)) :=
  marczewskiBurstinMeasurableSpace (silverCubes d)
    (fun _ hP _ ↦ exists_silverCube_subset_disjoint_iUnion hP)

end SilverCubeSigmaClosure

end Papers.arxiv_2506_06458
