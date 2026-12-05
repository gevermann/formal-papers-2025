module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka,
   "Friedman's $\mathsf{WD}$ is not parameter-free sequential", arXiv:2509.14222,
   https://arxiv.org/abs/2509.14222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14222.SecondLemmaGood

/-!
# One-Step `Good2` Extensions and the Countable Dense Family `\mathcal{G}`

This module formalizes `Lemma SectionWDExtensionLemma` (`sectionWDExtensionLemma`), the countable
dense family $\mathcal{G}$ (`gSet`, `gFamily`) of extension conditions for the back-and-forth
construction, and the existence of a $\mathcal{D}$-generic filter for
$\mathcal{D} = \mathcal{T} \cup \mathcal{S} \cup \mathcal{G}$ (`exists_generic_dFamily`).

## Main declarations

- `Papers.arxiv_2509_14222.sectionWDExtensionLemma`: extends a `Good2 σ` sequence `s` by a
  prescribed `Good1` generator `a`.
- `Papers.arxiv_2509_14222.gSet`, `Papers.arxiv_2509_14222.gFamily`,
  `Papers.arxiv_2509_14222.countable_gFamily`, `Papers.arxiv_2509_14222.isDense_gSet`,
  `Papers.arxiv_2509_14222.gFamily_countable_dense`: the countable dense family $\mathcal{G}$.
- `Papers.arxiv_2509_14222.dFamily`, `Papers.arxiv_2509_14222.countable_dFamily`,
  `Papers.arxiv_2509_14222.isDense_dFamily`, `Papers.arxiv_2509_14222.exists_generic_dFamily`:
  the combined countable dense family $\mathcal{D}$ and existence of a $\mathcal{D}$-generic
  filter.
-/

@[expose] public section

namespace Papers.arxiv_2509_14222

section SectionWDExtension

private def subrelCongr {r : VStar → VStar → Prop} {S T : Set VStar} (hST : S = T) :
    Subrel r (· ∈ S) ≃r Subrel r (· ∈ T) where
  toFun x := ⟨x.1, hST ▸ x.2⟩
  invFun y := ⟨y.1, hST.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma sectionWDExtensionLemma_nonempty (σ : ForcingCond) (s : List (VStar × VStar))
    (hs : Good2 σ s) (a : VStar) (ha : Good1 σ (s.map Prod.fst ++ [a]))
    (hne : s ≠ []) :
    ∃ (τ : ForcingCond) (b : VStar), τ ≤ σ ∧ Good2 τ (s ++ [(a, b)]) := by
  classical
  let xs := s.map Prod.fst
  let ys := s.map Prod.snd
  let W₀ := DeltaList σ xs
  let W₁ := DeltaList σ (xs ++ [a])
  let W₀' := DeltaList σ ys
  by_cases ha₀ : a ∈ W₀
  · have hW₁ : W₁ = W₀ := Set.Subset.antisymm
      (delta_subset_of_closed (fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact mem_deltaList_of_mem hx
        · exact ha₀)
        (fun _ _ _ _ _ hu hv hXu hXv hx ↦ mem_delta_of_diff hu hv hXu hXv hx)
        (fun _ _ _ _ A B hu hXu hXv hA hB heq ↦ mem_delta_of_mod A B hu hXu hXv hA hB heq))
      (deltaList_mono fun x hx ↦ by simp [hx])
    rcases hs with ⟨hxs, hys, f, hf⟩
    let b := (f ⟨a, ha₀⟩).1
    have hb₀ : b ∈ W₀' := (f ⟨a, ha₀⟩).2
    have hW₁' : DeltaList σ (ys ++ [b]) = W₀' := Set.Subset.antisymm
      (delta_subset_of_closed (fun y hy ↦ by
        simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact mem_deltaList_of_mem hy
        · exact hb₀)
        (fun _ _ _ _ _ hu hv hXu hXv hx ↦ mem_delta_of_diff hu hv hXu hXv hx)
        (fun _ _ _ _ A B hu hXu hXv hA hB heq ↦ mem_delta_of_mod A B hu hXu hXv hA hB heq))
      (deltaList_mono fun y hy ↦ by simp [hy])
    have hfst_eq : (s ++ [(a, b)]).map Prod.fst = xs ++ [a] := by simp [xs]
    have hsnd_eq : (s ++ [(a, b)]).map Prod.snd = ys ++ [b] := by simp [ys]
    have hys' : Good1 σ (ys ++ [b]) := by
      refine ⟨hW₁'.symm ▸ hys.1, fun u Xu A B hu hXu hA hB ↦ ?_⟩
      have hA' : (A : Set VStar) ⊆ DeltaList σ (s.map Prod.snd) := by
        change (A : Set VStar) ⊆ W₀'; rw [← hW₁']; exact hA
      have hB' : (B : Set VStar) ⊆ DeltaList σ (s.map Prod.snd) := by
        change (B : Set VStar) ⊆ W₀'; rw [← hW₁']; exact hB
      have hu' : u ∈ DeltaList σ (s.map Prod.snd) := by
        change u ∈ W₀'; rw [← hW₁']; exact hu
      obtain ⟨v, hv, Xv, hvX, heq⟩ := hys.2 A B hu' hXu hA' hB'
      exact ⟨v, hW₁'.symm ▸ hv, Xv, hvX, heq⟩
    have hW₀_def : W₀ = DeltaList σ (s.map Prod.fst) := rfl
    refine ⟨σ, b, le_rfl, hfst_eq.symm ▸ ha, hsnd_eq.symm ▸ hys', ?_, fun p hp hp1 ↦ ?_⟩
    · refine ((subrelCongr (by rw [hfst_eq]; exact hW₁.trans hW₀_def)).trans f).trans
        (subrelCongr ?_)
      rw [hsnd_eq, hW₁']
    · simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · rw [hfst_eq] at hp1
        change p.1 ∈ W₁ at hp1
        rw [hW₁, hW₀_def] at hp1
        exact hf p hp hp1
      · rfl
  · rcases hs with ⟨hxs, hys, f, hf⟩
    obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil s hne
    let w₀ := p₀.1
    have hw₀ : w₀ ∈ W₀ := mem_deltaList_of_mem (List.mem_map.mpr ⟨p₀, hp₀, rfl⟩)
    obtain ⟨Xw₀, hXw₀⟩ := ForcingCond.mem_dom_iff.mp (hxs.1 hw₀)
    have hgw₀ : (f ⟨w₀, hw₀⟩).1 ∈ W₀' := (f ⟨w₀, hw₀⟩).2
    obtain ⟨Xgw₀, hXgw₀⟩ := ForcingCond.mem_dom_iff.mp (hys.1 hgw₀)
    have hdom_ne : σ.dom.Nonempty := ⟨w₀, hxs.1 hw₀⟩
    obtain ⟨Cfam, remC, hC_inf, hC_sub, hC_disj, hremC_sub, hremC_inf, hC_disj_rem⟩ :=
      exists_infinite_partition σ.infinite_interImages_sdiff_dom
    obtain ⟨Dfam, remD, hD_inf, hD_sub, hD_disj, hremD_sub, hremD_inf, hD_disj_rem⟩ :=
      exists_infinite_partition σ.infinite_compl_unionImages
    let C := Cfam 0
    let D := Dfam 0
    have hCinf := hC_inf 0
    have hCsub : C ⊆ σ.interImages \ σ.dom := hC_sub 0
    have hDinf := hD_inf 0
    have hDsub : D ⊆ σ.unionImagesᶜ := hD_sub 0
    let enumC := Classical.choose (exists_nat_injection_of_infinite hCinf)
    have henumC : ∀ k, enumC k ∈ C :=
      Classical.choose_spec (exists_nat_injection_of_infinite hCinf)
    let enumD := Classical.choose (exists_nat_injection_of_infinite hDinf)
    have henumD : ∀ k, enumD k ∈ D :=
      Classical.choose_spec (exists_nat_injection_of_infinite hDinf)
    let inInter : VStar → Prop := fun x ↦
      ∀ ⦃u : VStar⦄ ⦃Xu : XFamily⦄, u ∈ W₀ → σ.toFun u = some Xu → x ∈ (Xu : Set VStar)
    have hinter_or_nunion : ∀ x ∈ W₁ \ W₀,
        inInter x ∨ ∀ ⦃u : VStar⦄ ⦃Xu : XFamily⦄, u ∈ W₀ → σ.toFun u = some Xu →
          x ∉ (Xu : Set VStar) := by
      intro x ⟨_, hnx₀⟩
      by_cases hinter : inInter x
      · exact Or.inl hinter
      · right
        intro u Xu hu hXu hxXu
        apply hinter
        intro v Xv hv hXv
        by_contra hnxXv
        exact hnx₀ (mem_delta_of_diff hu hv hXu hXv ⟨hxXu, hnxXv⟩)
    let g : VStar → VStar := fun x ↦
      if hx : x ∈ W₀ then (f ⟨x, hx⟩).1
      else if inInter x then enumC (encVStar x)
      else enumD (encVStar x)
    have hg_W₀ : ∀ {x} (hx : x ∈ W₀), g x = (f ⟨x, hx⟩).1 := fun hx ↦ by simp [g, hx]
    have hg_W₀_mem : ∀ {x}, x ∈ W₀ → g x ∈ W₀' := fun {x} hx ↦ by
      rw [hg_W₀ hx]; exact (f ⟨x, hx⟩).2
    have hg_nW₀_C : ∀ {x}, x ∉ W₀ → inInter x → g x ∈ C := fun hnx hi ↦ by
      simp [g, hnx, hi, henumC]
    have hg_nW₀_D : ∀ {x}, x ∉ W₀ → ¬ inInter x → g x ∈ D := fun hnx hni ↦ by
      simp [g, hnx, hni, henumD]
    have hCD_disj : Disjoint C D := by
      rw [Set.disjoint_left]
      intro z hzC hzD
      exact (hDsub hzD) (σ.interImages_subset_unionImages hdom_ne (hCsub hzC).1)
    have hCW₀'_disj : Disjoint C W₀' := by
      rw [Set.disjoint_left]
      intro z hzC hzW₀'
      exact (hCsub hzC).2 (hys.1 hzW₀')
    have hDW₀'_disj : Disjoint D W₀' := by
      rw [Set.disjoint_left]
      intro z hzD hzW₀'
      exact (hDsub hzD) (σ.dom_subset_unionImages (hys.1 hzW₀'))
    have hg_inj : Set.InjOn g W₁ := by
      intro x₁ hx₁ x₂ hx₂ heq
      by_cases h1 : x₁ ∈ W₀ <;> by_cases h2 : x₂ ∈ W₀
      · rw [hg_W₀ h1, hg_W₀ h2] at heq
        exact congrArg Subtype.val (f.injective (Subtype.ext heq))
      · by_cases hi2 : inInter x₂
        · exact absurd (heq ▸ hg_W₀_mem h1) (Set.disjoint_left.mp hCW₀'_disj (hg_nW₀_C h2 hi2))
        · exact absurd (heq ▸ hg_W₀_mem h1) (Set.disjoint_left.mp hDW₀'_disj (hg_nW₀_D h2 hi2))
      · by_cases hi1 : inInter x₁
        · exact absurd (heq.symm ▸ hg_W₀_mem h2)
            (Set.disjoint_left.mp hCW₀'_disj (hg_nW₀_C h1 hi1))
        · exact absurd (heq.symm ▸ hg_W₀_mem h2)
            (Set.disjoint_left.mp hDW₀'_disj (hg_nW₀_D h1 hi1))
      · by_cases hi1 : inInter x₁ <;> by_cases hi2 : inInter x₂
        · simp only [g, h1, h2, hi1, hi2, ↓reduceDIte, ↓reduceIte] at heq
          exact encVStar.injective (enumC.injective heq)
        · have hc1 : g x₁ ∈ C := hg_nW₀_C h1 hi1
          have hd2 : g x₂ ∈ D := hg_nW₀_D h2 hi2
          rw [heq] at hc1
          exact absurd hd2 (Set.disjoint_left.mp hCD_disj hc1)
        · have hc2 : g x₂ ∈ C := hg_nW₀_C h2 hi2
          have hd1 : g x₁ ∈ D := hg_nW₀_D h1 hi1
          rw [← heq] at hc2
          exact absurd hd1 (Set.disjoint_left.mp hCD_disj hc2)
        · simp only [g, h1, h2, hi1, hi2, ↓reduceDIte, ↓reduceIte] at heq
          exact encVStar.injective (enumD.injective heq)
    have hW₁_sub_dom : W₁ ⊆ σ.dom := ha.1
    let setA : VStar → Finset VStar := fun v ↦
      if hv : v ∈ W₁ then
        let Xv := Classical.choose (ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hv))
        (sdiff_finite_xFamily Xw₀ Xv).toFinset
      else ∅
    let setB : VStar → Finset VStar := fun v ↦
      if hv : v ∈ W₁ then
        let Xv := Classical.choose (ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hv))
        (sdiff_finite_xFamily Xv Xw₀).toFinset
      else ∅
    have setAB_spec : ∀ {v : VStar} (hv : v ∈ W₁) {Xv : XFamily}, σ.toFun v = some Xv →
        (setA v : Set VStar) = (Xw₀ : Set VStar) \ (Xv : Set VStar) ∧
        (setB v : Set VStar) = (Xv : Set VStar) \ (Xw₀ : Set VStar) ∧
        (setA v : Set VStar) ⊆ W₁ ∧ (setB v : Set VStar) ⊆ W₁ := by
      intro v hv Xv hXv
      have hspec := Classical.choose_spec (ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hv))
      have hXv_eq : Classical.choose (ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hv)) = Xv :=
        Option.some.inj (hspec.symm.trans hXv)
      have hA_eq : (setA v : Set VStar) = (Xw₀ : Set VStar) \ (Xv : Set VStar) := by
        simp only [setA, hv, ↓reduceDIte, Set.Finite.coe_toFinset, hXv_eq]
      have hB_eq : (setB v : Set VStar) = (Xv : Set VStar) \ (Xw₀ : Set VStar) := by
        simp only [setB, hv, ↓reduceDIte, Set.Finite.coe_toFinset, hXv_eq]
      have hw₀₁ : w₀ ∈ W₁ := deltaList_mono (fun x hx ↦ by simp [hx]) hw₀
      refine ⟨hA_eq, hB_eq, ?_, ?_⟩
      · rw [hA_eq]; intro x hx; exact mem_delta_of_diff hw₀₁ hv hXw₀ hXv hx
      · rw [hB_eq]; intro x hx; exact mem_delta_of_diff hv hw₀₁ hXv hXw₀ hx
    let newImg : VStar → XFamily := fun v ↦
      editX Xgw₀ ((setA v).image g) ((setB v).image g)
    let toFun' : VStar → Option XFamily := fun y ↦
      if hy : ∃ v ∈ W₁ \ W₀, g v = y then some (newImg (Classical.choose hy))
      else σ.toFun y
    have htoFun'_mem_W₁ : ∀ {v : VStar} (hv : v ∈ W₁) (hnv : v ∉ W₀),
        toFun' (g v) = some (newImg v) := by
      intro v hv hnv
      have hex : ∃ w ∈ W₁ \ W₀, g w = g v := ⟨v, ⟨hv, hnv⟩, rfl⟩
      dsimp only [toFun']
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hspec := Classical.choose_spec hex
      rw [hg_inj hspec.1.1 hv hspec.2]
    have htoFun'_nCD : ∀ {y : VStar}, y ∉ C → y ∉ D → toFun' y = σ.toFun y := by
      intro y hyC hyD
      have hnot : ¬ ∃ v ∈ W₁ \ W₀, g v = y := by
        rintro ⟨v, ⟨_, hnv⟩, rfl⟩
        by_cases hiv : inInter v
        · exact hyC (hg_nW₀_C hnv hiv)
        · exact hyD (hg_nW₀_D hnv hiv)
      simp only [toFun', hnot, ↓reduceDIte]
    have htoFun'_le : ∀ {y : VStar} {Y : XFamily}, σ.toFun y = some Y → toFun' y = some Y := by
      intro y Y hy
      have hy_dom : y ∈ σ.dom := ForcingCond.mem_dom_iff.mpr ⟨Y, hy⟩
      have hyC : y ∉ C := fun h ↦ (hCsub h).2 hy_dom
      have hyD : y ∉ D := fun h ↦ (hDsub h) (σ.dom_subset_unionImages hy_dom)
      rw [htoFun'_nCD hyC hyD, hy]
    have hstar : ∀ (u z : VStar), u ∈ W₁ → z ∈ W₁ →
        ((∃ Xz : XFamily, σ.toFun z = some Xz ∧ u ∈ (Xz : Set VStar)) ↔
         (∃ Xgz : XFamily, toFun' (g z) = some Xgz ∧ g u ∈ (Xgz : Set VStar))) := by
      intro u z hu hz
      have hI : ∀ ⦃w : VStar⦄ (hw : w ∈ W₀) {Xw : XFamily} (hXw : σ.toFun w = some Xw),
          u ∈ (Xw : Set VStar) ↔
            ∃ Xgw : XFamily, toFun' (g w) = some Xgw ∧ g u ∈ (Xgw : Set VStar) := by
        intro w hw Xw hXw
        have hgw : (f ⟨w, hw⟩).1 ∈ W₀' := (f ⟨w, hw⟩).2
        obtain ⟨Xgw, hXgw⟩ := ForcingCond.mem_dom_iff.mp (hys.1 hgw)
        rw [← hg_W₀ hw] at hXgw
        have hτgw : toFun' (g w) = some Xgw := htoFun'_le hXgw
        have hrhs : (∃ Xgw' : XFamily, toFun' (g w) = some Xgw' ∧ g u ∈ (Xgw' : Set VStar)) ↔
            g u ∈ (Xgw : Set VStar) :=
          ⟨fun ⟨X, hX, hmem⟩ ↦ Option.some.inj (hτgw.symm.trans hX) ▸ hmem,
           fun hmem ↦ ⟨Xgw, hτgw, hmem⟩⟩
        rw [hrhs]
        by_cases hu₀ : u ∈ W₀
        · have hrel := f.map_rel_iff (a := ⟨u, hu₀⟩) (b := ⟨w, hw⟩)
          change sigmaMem σ (f ⟨u, hu₀⟩).1 (f ⟨w, hw⟩).1 ↔ sigmaMem σ u w at hrel
          rw [← hg_W₀ hu₀, ← hg_W₀ hw] at hrel
          have hl : u ∈ (Xw : Set VStar) ↔ sigmaMem σ u w :=
            ⟨fun h ↦ ⟨Xw, hXw, h⟩, fun ⟨X, hX, h⟩ ↦ Option.some.inj (hXw.symm.trans hX) ▸ h⟩
          have hr : g u ∈ (Xgw : Set VStar) ↔ sigmaMem σ (g u) (g w) :=
            ⟨fun h ↦ ⟨Xgw, hXgw, h⟩, fun ⟨X, hX, h⟩ ↦ Option.some.inj (hXgw.symm.trans hX) ▸ h⟩
          rw [hl, hr, hrel]
        · rcases hinter_or_nunion u ⟨hu, hu₀⟩ with hiu | hniu
          · have h1 : u ∈ (Xw : Set VStar) := hiu hw hXw
            have h2 : g u ∈ (Xgw : Set VStar) := (hCsub (hg_nW₀_C hu₀ hiu)).1 hXgw
            exact iff_of_true h1 h2
          · have h1 : u ∉ (Xw : Set VStar) := hniu hw hXw
            have h2 : g u ∉ (Xgw : Set VStar) := fun hmem ↦
              (hDsub (hg_nW₀_D hu₀ fun hi ↦ hniu hw hXw (hi hw hXw))) ⟨_, Xgw, hXgw, hmem⟩
            exact iff_of_false h1 h2
      by_cases hz₀ : z ∈ W₀
      · obtain ⟨Xz, hXz⟩ := ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hz)
        have hl : (∃ X : XFamily, σ.toFun z = some X ∧ u ∈ (X : Set VStar)) ↔
            u ∈ (Xz : Set VStar) :=
          ⟨fun ⟨X, hX, h⟩ ↦ Option.some.inj (hXz.symm.trans hX) ▸ h, fun h ↦ ⟨Xz, hXz, h⟩⟩
        rw [hl]
        exact hI hz₀ hXz
      · obtain ⟨Xz, hXz⟩ := ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hz)
        obtain ⟨hA_eq, hB_eq, hA_sub, hB_sub⟩ := setAB_spec hz hXz
        have hτgz := htoFun'_mem_W₁ hz hz₀
        have hl : (∃ X : XFamily, σ.toFun z = some X ∧ u ∈ (X : Set VStar)) ↔
            u ∈ (Xz : Set VStar) :=
          ⟨fun ⟨X, hX, h⟩ ↦ Option.some.inj (hXz.symm.trans hX) ▸ h, fun h ↦ ⟨Xz, hXz, h⟩⟩
        have hr : (∃ X : XFamily, toFun' (g z) = some X ∧ g u ∈ (X : Set VStar)) ↔
            g u ∈ (newImg z : Set VStar) :=
          ⟨fun ⟨X, hX, h⟩ ↦ Option.some.inj (hτgz.symm.trans hX) ▸ h, fun h ↦ ⟨newImg z, hτgz, h⟩⟩
        rw [hl, hr]
        have hXz_eq : (Xz : Set VStar) =
            ((Xw₀ : Set VStar) \ (setA z : Set VStar)) ∪ (setB z : Set VStar) := by
          rw [hA_eq, hB_eq]
          ext t; by_cases t ∈ (Xw₀ : Set VStar) <;> by_cases t ∈ (Xz : Set VStar) <;> simp_all
        have hnew_eq : (newImg z : Set VStar) =
            ((Xgw₀ : Set VStar) \ (g '' (setA z : Set VStar))) ∪ (g '' (setB z : Set VStar)) := by
          simp [newImg]
        rw [hXz_eq, hnew_eq]
        have hgu_A : g u ∈ g '' (setA z : Set VStar) ↔ u ∈ (setA z : Set VStar) :=
          ⟨fun ⟨x, hx, heq⟩ ↦ (hg_inj (hA_sub hx) hu heq) ▸ hx, fun h ↦ ⟨u, h, rfl⟩⟩
        have hgu_B : g u ∈ g '' (setB z : Set VStar) ↔ u ∈ (setB z : Set VStar) :=
          ⟨fun ⟨x, hx, heq⟩ ↦ (hg_inj (hB_sub hx) hu heq) ▸ hx, fun h ↦ ⟨u, h, rfl⟩⟩
        have hIw₀ := hI hw₀ hXw₀
        have hτgw₀ : toFun' (g w₀) = some Xgw₀ := htoFun'_le (by rw [hg_W₀ hw₀]; exact hXgw₀)
        have hrhs_w₀ : (∃ X : XFamily, toFun' (g w₀) = some X ∧ g u ∈ (X : Set VStar)) ↔
            g u ∈ (Xgw₀ : Set VStar) :=
          ⟨fun ⟨X, hX, h⟩ ↦ Option.some.inj (hτgw₀.symm.trans hX) ▸ h, fun h ↦ ⟨Xgw₀, hτgw₀, h⟩⟩
        rw [hrhs_w₀] at hIw₀
        simp only [Set.mem_union, Set.mem_sdiff, hgu_A, hgu_B, hIw₀]
    have hinj_dom : ∀ ⦃y₁ y₂ : VStar⦄ ⦃Y : XFamily⦄,
        toFun' y₁ = some Y → toFun' y₂ = some Y → y₁ = y₂ := by
      have hne_mixed : ∀ {v : VStar} (hv : v ∈ W₁) (hnv : v ∉ W₀)
          {u : VStar} {Xu : XFamily}, σ.toFun u = some Xu → newImg v ≠ Xu := by
        intro v hv hnv u Xu hu hEq
        obtain ⟨Xv, hXv⟩ := ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hv)
        obtain ⟨hA_eq, hB_eq, hA_sub, hB_sub⟩ := setAB_spec hv hXv
        have hstar_diff : ((setA v : Set VStar) \ W₀).Nonempty ∨
            ((setB v : Set VStar) \ W₀).Nonempty := by
          by_contra hboth
          rw [not_or, Set.not_nonempty_iff_eq_empty, Set.not_nonempty_iff_eq_empty] at hboth
          have hA_sub0 : (setA v : Set VStar) ⊆ W₀ := Set.sdiff_eq_empty.mp hboth.1
          have hB_sub0 : (setB v : Set VStar) ⊆ W₀ := Set.sdiff_eq_empty.mp hboth.2
          obtain ⟨v', hv', Xv', hv'X, heqv'⟩ :=
            hxs.2 (setA v) (setB v) hw₀ hXw₀ hA_sub0 hB_sub0
          have hXv_eq : (Xv : Set VStar) = (Xv' : Set VStar) := by
            rw [heqv', hA_eq, hB_eq]
            ext t; by_cases t ∈ (Xw₀ : Set VStar) <;> by_cases t ∈ (Xv : Set VStar) <;> simp_all
          exact hnv (σ.injOn_dom hXv (SetLike.coe_injective hXv_eq ▸ hv'X) ▸ hv')
        rcases hstar_diff with ⟨x, hxA, hnx₀⟩ | ⟨x, hxB, hnx₀⟩
        · have hxW₁ := hA_sub hxA
          have hxXw₀ : x ∈ (Xw₀ : Set VStar) := by rw [hA_eq] at hxA; exact hxA.1
          have hix : inInter x := by
            rcases hinter_or_nunion x ⟨hxW₁, hnx₀⟩ with hi | hni
            · exact hi
            · exact absurd hxXw₀ (hni hw₀ hXw₀)
          have hgxC : g x ∈ C := hg_nW₀_C hnx₀ hix
          have hgxXu : g x ∈ (Xu : Set VStar) := (hCsub hgxC).1 hu
          have hgx_in : g x ∈ (newImg v : Set VStar) := hEq ▸ hgxXu
          have hgx_A : g x ∈ g '' (setA v : Set VStar) := ⟨x, hxA, rfl⟩
          have hgx_nB : g x ∉ g '' (setB v : Set VStar) := by
            rintro ⟨y, hyB, heqy⟩
            have hxy : y = x := hg_inj (hB_sub hyB) hxW₁ heqy
            subst hxy
            rw [hA_eq] at hxA
            rw [hB_eq] at hyB
            exact hyB.2 hxA.1
          simp only [newImg, coe_editX, Finset.coe_image, Set.mem_union, Set.mem_sdiff] at hgx_in
          rcases hgx_in with ⟨_, hna⟩ | hb
          · exact hna hgx_A
          · exact hgx_nB hb
        · have hxW₁ := hB_sub hxB
          have hx_nXw₀ : x ∉ (Xw₀ : Set VStar) := by rw [hB_eq] at hxB; exact hxB.2
          have hnix : ¬ inInter x := fun hi ↦ hx_nXw₀ (hi hw₀ hXw₀)
          have hgxD : g x ∈ D := hg_nW₀_D hnx₀ hnix
          have hgx_in : g x ∈ (newImg v : Set VStar) := by
            simp only [newImg, coe_editX, Finset.coe_image, Set.mem_union, Set.mem_sdiff]
            exact Or.inr ⟨x, hxB, rfl⟩
          have hgx_Xu : g x ∈ (Xu : Set VStar) := hEq ▸ hgx_in
          exact (hDsub hgxD) ⟨u, Xu, hu, hgx_Xu⟩
      intro y₁ y₂ Y h₁ h₂
      dsimp only [toFun'] at h₁ h₂
      split_ifs at h₁ with hex₁ <;> split_ifs at h₂ with hex₂
      · have hspec₁ := Classical.choose_spec hex₁
        have hspec₂ := Classical.choose_spec hex₂
        let v₁ := Classical.choose hex₁
        let v₂ := Classical.choose hex₂
        have hy₁ : g v₁ = y₁ := hspec₁.2
        have hy₂ : g v₂ = y₂ := hspec₂.2
        have hImg : newImg v₁ = newImg v₂ := Option.some.inj (h₁.trans h₂.symm)
        obtain ⟨Xv₁, hXv₁⟩ := ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hspec₁.1.1)
        obtain ⟨Xv₂, hXv₂⟩ := ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hspec₂.1.1)
        obtain ⟨hA₁, hB₁, hA₁_sub, hB₁_sub⟩ := setAB_spec hspec₁.1.1 hXv₁
        obtain ⟨hA₂, hB₂, hA₂_sub, hB₂_sub⟩ := setAB_spec hspec₂.1.1 hXv₂
        have hXv_eq : (Xv₁ : Set VStar) = (Xv₂ : Set VStar) := Set.ext fun t ↦ by
          by_cases ht : t ∈ W₁
          · have hτgv₁ : toFun' (g v₁) = some (newImg v₁) :=
              htoFun'_mem_W₁ hspec₁.1.1 hspec₁.1.2
            have hτgv₂ : toFun' (g v₂) = some (newImg v₂) :=
              htoFun'_mem_W₁ hspec₂.1.1 hspec₂.1.2
            have hs1 := hstar t v₁ ht hspec₁.1.1
            have hs2 := hstar t v₂ ht hspec₂.1.1
            have hl1 : t ∈ (Xv₁ : Set VStar) ↔
                ∃ Xz : XFamily, σ.toFun v₁ = some Xz ∧ t ∈ (Xz : Set VStar) :=
              ⟨fun h ↦ ⟨Xv₁, hXv₁, h⟩, fun ⟨X, hX, h⟩ ↦ Option.some.inj (hXv₁.symm.trans hX) ▸ h⟩
            have hl2 : t ∈ (Xv₂ : Set VStar) ↔
                ∃ Xz : XFamily, σ.toFun v₂ = some Xz ∧ t ∈ (Xz : Set VStar) :=
              ⟨fun h ↦ ⟨Xv₂, hXv₂, h⟩, fun ⟨X, hX, h⟩ ↦ Option.some.inj (hXv₂.symm.trans hX) ▸ h⟩
            have hr1 : (∃ Xgz : XFamily, toFun' (g v₁) = some Xgz ∧ g t ∈ (Xgz : Set VStar)) ↔
                g t ∈ (newImg v₁ : Set VStar) :=
              ⟨fun ⟨X, hX, h⟩ ↦ Option.some.inj (hτgv₁.symm.trans hX) ▸ h,
               fun h ↦ ⟨newImg v₁, hτgv₁, h⟩⟩
            have hr2 : (∃ Xgz : XFamily, toFun' (g v₂) = some Xgz ∧ g t ∈ (Xgz : Set VStar)) ↔
                g t ∈ (newImg v₂ : Set VStar) :=
              ⟨fun ⟨X, hX, h⟩ ↦ Option.some.inj (hτgv₂.symm.trans hX) ▸ h,
               fun h ↦ ⟨newImg v₂, hτgv₂, h⟩⟩
            rw [hl1, hs1, hr1, hImg, ← hr2, ← hs2, ← hl2]
          · have ht1 : t ∈ (Xv₁ : Set VStar) ↔ t ∈ (Xw₀ : Set VStar) := by
              have hntA : t ∉ (setA v₁ : Set VStar) := fun h ↦ ht (hA₁_sub h)
              have hntB : t ∉ (setB v₁ : Set VStar) := fun h ↦ ht (hB₁_sub h)
              rw [hA₁] at hntA; rw [hB₁] at hntB
              by_cases hw0 : t ∈ (Xw₀ : Set VStar) <;> by_cases hv1 : t ∈ (Xv₁ : Set VStar) <;>
                simp_all
            have ht2 : t ∈ (Xv₂ : Set VStar) ↔ t ∈ (Xw₀ : Set VStar) := by
              have hntA : t ∉ (setA v₂ : Set VStar) := fun h ↦ ht (hA₂_sub h)
              have hntB : t ∉ (setB v₂ : Set VStar) := fun h ↦ ht (hB₂_sub h)
              rw [hA₂] at hntA; rw [hB₂] at hntB
              by_cases hw0 : t ∈ (Xw₀ : Set VStar) <;> by_cases hv2 : t ∈ (Xv₂ : Set VStar) <;>
                simp_all
            rw [ht1, ht2]
        have hv_eq := σ.injOn_dom hXv₁ (SetLike.coe_injective hXv_eq ▸ hXv₂)
        rw [← hy₁, ← hy₂]
        exact congrArg g hv_eq
      · have hspec := Classical.choose_spec hex₁
        exact absurd (Option.some.inj h₁) (hne_mixed hspec.1.1 hspec.1.2 h₂)
      · have hspec := Classical.choose_spec hex₂
        exact absurd (Option.some.inj h₂) (hne_mixed hspec.1.1 hspec.1.2 h₁)
      · exact σ.injOn_dom h₁ h₂
    have hself_mem : ∀ ⦃y : VStar⦄ ⦃Y : XFamily⦄, toFun' y = some Y → y ∈ (Y : Set VStar) := by
      intro y Y hy
      dsimp only [toFun'] at hy
      split_ifs at hy with hex
      · have hspec := Classical.choose_spec hex
        let v := Classical.choose hex
        have hyv : g v = y := hspec.2
        have hY : newImg v = Y := Option.some.inj hy
        rw [← hyv, ← hY]
        obtain ⟨Xv, hXv⟩ := ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hspec.1.1)
        obtain ⟨hA_eq, hB_eq, hA_sub, _⟩ := setAB_spec hspec.1.1 hXv
        have hvXv : v ∈ (Xv : Set VStar) := σ.self_mem hXv
        by_cases hvXw₀ : v ∈ (Xw₀ : Set VStar)
        · have hv_nA : v ∉ (setA v : Set VStar) := by
            rw [hA_eq]; exact fun h ↦ h.2 hvXv
          have hgv_nA : g v ∉ g '' (setA v : Set VStar) := by
            rintro ⟨x, hxA, heqx⟩
            have hxv : x = v := hg_inj (hA_sub hxA) hspec.1.1 heqx
            rw [hxv] at hxA
            exact hv_nA hxA
          have hgv_Xgw₀ : g v ∈ (Xgw₀ : Set VStar) := by
            have hs := (hstar v w₀ hspec.1.1 (deltaList_mono (fun x hx ↦ by simp [hx]) hw₀)).mp
              ⟨Xw₀, hXw₀, hvXw₀⟩
            have hτgw₀ : toFun' (g w₀) = some Xgw₀ := htoFun'_le (by rw [hg_W₀ hw₀]; exact hXgw₀)
            obtain ⟨X, hX, hmem⟩ := hs
            exact Option.some.inj (hτgw₀.symm.trans hX) ▸ hmem
          simp only [newImg, coe_editX, Finset.coe_image, Set.mem_union, Set.mem_sdiff]
          exact Or.inl ⟨hgv_Xgw₀, hgv_nA⟩
        · have hvB : v ∈ (setB v : Set VStar) := by
            rw [hB_eq]; exact ⟨hvXv, hvXw₀⟩
          simp only [newImg, coe_editX, Finset.coe_image, Set.mem_union, Set.mem_sdiff]
          exact Or.inr ⟨v, hvB, rfl⟩
      · exact σ.self_mem hy
    have hinf_inter :
        ({x : VStar | ∀ ⦃u : VStar⦄ ⦃X : XFamily⦄, toFun' u = some X → x ∈ (X : Set VStar)} \
          {u : VStar | (toFun' u).isSome}).Infinite := by
      refine hremC_inf.mono fun z hz ↦ ?_
      have hz_inter : z ∈ σ.interImages := (hremC_sub hz).1
      have hz_ndom : z ∉ σ.dom := (hremC_sub hz).2
      have hz_nC : z ∉ C := fun h ↦ Set.disjoint_left.mp (hC_disj_rem 0) h hz
      have hz_nD : z ∉ D := fun h ↦
        (hDsub h) (σ.interImages_subset_unionImages hdom_ne hz_inter)
      refine ⟨fun u Y hu ↦ ?_, fun hsome ↦ ?_⟩
      · dsimp only [toFun'] at hu
        split_ifs at hu with hex
        · have hspec := Classical.choose_spec hex
          let v := Classical.choose hex
          have hY : newImg v = Y := Option.some.inj hu
          subst hY
          have hz_Xgw₀ : z ∈ (Xgw₀ : Set VStar) := hz_inter hXgw₀
          have hz_nA : z ∉ g '' (setA v : Set VStar) := by
            rintro ⟨x, _, rfl⟩
            by_cases hx₀ : x ∈ W₀
            · exact hz_ndom (hys.1 (hg_W₀_mem hx₀))
            · by_cases hix : inInter x
              · exact hz_nC (hg_nW₀_C hx₀ hix)
              · exact hz_nD (hg_nW₀_D hx₀ hix)
          simp only [newImg, coe_editX, Finset.coe_image, Set.mem_union, Set.mem_sdiff]
          exact Or.inl ⟨hz_Xgw₀, hz_nA⟩
        · exact hz_inter hu
      · rw [Set.mem_ofPred_eq, htoFun'_nCD hz_nC hz_nD] at hsome
        exact hz_ndom hsome
    have hinf_compl :
        ({x : VStar | ∃ (u : VStar) (X : XFamily),
          toFun' u = some X ∧ x ∈ (X : Set VStar)}ᶜ).Infinite := by
      refine hremD_inf.mono fun z hz ⟨u, Y, hu, hzY⟩ ↦ ?_
      have hz_nU : z ∉ σ.unionImages := hremD_sub hz
      have hz_nD : z ∉ D := fun h ↦ Set.disjoint_left.mp (hD_disj_rem 0) h hz
      dsimp only [toFun'] at hu
      split_ifs at hu with hex
      · have hspec := Classical.choose_spec hex
        let v := Classical.choose hex
        have hY : newImg v = Y := Option.some.inj hu
        subst hY
        simp only [newImg, coe_editX, Finset.coe_image, Set.mem_union, Set.mem_sdiff] at hzY
        rcases hzY with ⟨hz_Xgw₀, _⟩ | ⟨x, _, rfl⟩
        · exact hz_nU ⟨(f ⟨w₀, hw₀⟩).1, Xgw₀, hXgw₀, hz_Xgw₀⟩
        · by_cases hx₀ : x ∈ W₀
          · exact hz_nU (σ.dom_subset_unionImages (hys.1 (hg_W₀_mem hx₀)))
          · by_cases hix : inInter x
            · exact hz_nU (σ.interImages_subset_unionImages hdom_ne (hCsub (hg_nW₀_C hx₀ hix)).1)
            · exact hz_nD (hg_nW₀_D hx₀ hix)
      · exact hz_nU ⟨u, Y, hu, hzY⟩
    let τ : ForcingCond :=
      { toFun := toFun'
        injOn_dom := hinj_dom
        self_mem := hself_mem
        infinite_inter_diff_dom := hinf_inter
        infinite_compl_union := hinf_compl }
    have hτle : τ ≤ σ := fun u X hu ↦ htoFun'_le hu
    have ha₁ : a ∈ W₁ := mem_deltaList_of_mem (by simp)
    have hW₀'_sub_gW₁ : W₀' ⊆ g '' W₁ := by
      intro y hy
      let x := (f.symm ⟨y, hy⟩).1
      have hx₀ : x ∈ W₀ := (f.symm ⟨y, hy⟩).2
      have hx₁ : x ∈ W₁ := deltaList_mono (fun z hz ↦ by simp [hz]) hx₀
      refine ⟨x, hx₁, ?_⟩
      rw [hg_W₀ hx₀]
      exact congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)
    have hgW₁_dom : ∀ {w : VStar}, w ∈ W₁ → (τ.toFun (g w)).isSome := by
      intro w hw
      by_cases hw₀' : w ∈ W₀
      · obtain ⟨Y, hY⟩ := ForcingCond.mem_dom_iff.mp (hys.1 (hg_W₀_mem hw₀'))
        have hτY : τ.toFun (g w) = some Y := hτle hY
        simp [hτY]
      · have hτY : τ.toFun (g w) = some (newImg w) := htoFun'_mem_W₁ hw hw₀'
        simp [hτY]
    have hsymm_w₀ : ∀ {w : VStar} (hw : w ∈ W₁) {Yw : XFamily},
        τ.toFun (g w) = some Yw → ∀ y ∉ g '' W₁, y ∈ (Yw : Set VStar) ↔ y ∈ (Xgw₀ : Set VStar) := by
      intro w hw Yw hYw y hny
      by_cases hw₀' : w ∈ W₀
      · obtain ⟨Y', hY'⟩ := ForcingCond.mem_dom_iff.mp (hys.1 (hg_W₀_mem hw₀'))
        have hσgw : σ.toFun (g w) = some Yw := by
          have heq : Y' = Yw := Option.some.inj ((hτle hY').symm.trans hYw)
          rw [hY', heq]
        have hnyW₀' : y ∉ W₀' := fun hy' ↦ hny (hW₀'_sub_gW₁ hy')
        refine ⟨fun hyYw ↦ ?_, fun hyXgw₀ ↦ ?_⟩
        · by_contra hnyXgw₀
          exact hnyW₀' (mem_delta_of_diff (hg_W₀_mem hw₀') hgw₀ hσgw hXgw₀ ⟨hyYw, hnyXgw₀⟩)
        · by_contra hnyYw
          exact hnyW₀' (mem_delta_of_diff hgw₀ (hg_W₀_mem hw₀') hXgw₀ hσgw ⟨hyXgw₀, hnyYw⟩)
      · have hτgw : τ.toFun (g w) = some (newImg w) := htoFun'_mem_W₁ hw hw₀'
        have hY_eq : Yw = newImg w := Option.some.inj (hYw.symm.trans hτgw)
        obtain ⟨Xv, hXv⟩ := ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hw)
        obtain ⟨_, _, hA_sub, hB_sub⟩ := setAB_spec hw hXv
        have hnyA : y ∉ g '' (setA w : Set VStar) := by
          rintro ⟨x, hxA, rfl⟩; exact hny ⟨x, hA_sub hxA, rfl⟩
        have hnyB : y ∉ g '' (setB w : Set VStar) := by
          rintro ⟨x, hxB, rfl⟩; exact hny ⟨x, hB_sub hxB, rfl⟩
        rw [hY_eq]
        simp only [newImg, coe_editX, Finset.coe_image, Set.mem_union, Set.mem_sdiff, hnyA, hnyB,
          not_false_eq_true, and_true, or_false]
    have hmod_g : ∀ {u v : VStar} {Xu Xv Ygu Ygv : XFamily} (A B : Finset VStar),
        u ∈ W₁ → v ∈ W₁ → σ.toFun u = some Xu → σ.toFun v = some Xv →
        (A : Set VStar) ⊆ W₁ → (B : Set VStar) ⊆ W₁ →
        (Xv : Set VStar) = ((Xu : Set VStar) \ (A : Set VStar)) ∪ (B : Set VStar) →
        τ.toFun (g u) = some Ygu → τ.toFun (g v) = some Ygv →
        (Ygv : Set VStar) =
          ((Ygu : Set VStar) \ (A.image g : Set VStar)) ∪ (B.image g : Set VStar) := by
      intro u v Xu Xv Ygu Ygv A B hu hv hXu hXv hA hB heq hYgu hYgv
      ext y
      by_cases hy : y ∈ g '' W₁
      · obtain ⟨t, ht, rfl⟩ := hy
        have htv : t ∈ (Xv : Set VStar) ↔ g t ∈ (Ygv : Set VStar) := by
          have hs := hstar t v ht hv
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · obtain ⟨X, hX, hmem⟩ := hs.mp ⟨Xv, hXv, h⟩
            exact Option.some.inj (hYgv.symm.trans hX) ▸ hmem
          · obtain ⟨X, hX, hmem⟩ := hs.mpr ⟨Ygv, hYgv, h⟩
            exact Option.some.inj (hXv.symm.trans hX) ▸ hmem
        have htu : t ∈ (Xu : Set VStar) ↔ g t ∈ (Ygu : Set VStar) := by
          have hs := hstar t u ht hu
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · obtain ⟨X, hX, hmem⟩ := hs.mp ⟨Xu, hXu, h⟩
            exact Option.some.inj (hYgu.symm.trans hX) ▸ hmem
          · obtain ⟨X, hX, hmem⟩ := hs.mpr ⟨Ygu, hYgu, h⟩
            exact Option.some.inj (hXu.symm.trans hX) ▸ hmem
        have htA : t ∈ A ↔ g t ∈ A.image g := by
          simp only [Finset.mem_image]
          exact ⟨fun h ↦ ⟨t, h, rfl⟩, fun ⟨x, hx, heqx⟩ ↦ (hg_inj (hA hx) ht heqx) ▸ hx⟩
        have htB : t ∈ B ↔ g t ∈ B.image g := by
          simp only [Finset.mem_image]
          exact ⟨fun h ↦ ⟨t, h, rfl⟩, fun ⟨x, hx, heqx⟩ ↦ (hg_inj (hB hx) ht heqx) ▸ hx⟩
        rw [← htv, heq]
        simp only [Set.mem_union, Set.mem_sdiff, Finset.mem_coe, htA, htB, htu]
      · have hyA : y ∉ (A.image g : Set VStar) := by
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
          rintro ⟨x, hx, rfl⟩; exact hy ⟨x, hA hx, rfl⟩
        have hyB : y ∉ (B.image g : Set VStar) := by
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
          rintro ⟨x, hx, rfl⟩; exact hy ⟨x, hB hx, rfl⟩
        simp only [Set.mem_union, Set.mem_sdiff, hyA, hyB, not_false_eq_true, and_true, or_false]
        exact (hsymm_w₀ hv hYgv y hy).trans (hsymm_w₀ hu hYgu y hy).symm
    have hgW₁_sub_Δ : g '' W₁ ⊆ DeltaList τ (ys ++ [g a]) := by
      rintro _ ⟨x, hx, rfl⟩
      have hsub : W₁ ⊆ {w | w ∈ W₁ ∧ g w ∈ DeltaList τ (ys ++ [g a])} := by
        refine delta_subset_of_closed (fun w hw ↦ ?_) ?_ ?_
        · simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at hw
          refine ⟨mem_deltaList_of_mem (by simp [hw]), ?_⟩
          rcases hw with hw | rfl
          · have hw₀' : w ∈ W₀ := mem_deltaList_of_mem hw
            have hgw_W₀' : g w ∈ W₀' := hg_W₀_mem hw₀'
            have hΔys : DeltaList τ ys = W₀' := deltaList_eq_of_le_of_good1 hτle hys
            exact deltaList_mono (fun z hz ↦ by simp [hz]) (hΔys ▸ hgw_W₀')
          · exact mem_deltaList_of_mem (by simp)
        · intro u v z Xu Xv hu hv hXu hXv hz
          have hz₁ : z ∈ W₁ := mem_delta_of_diff hu.1 hv.1 hXu hXv hz
          refine ⟨hz₁, ?_⟩
          obtain ⟨Ygu, hYgu⟩ := Option.isSome_iff_exists.mp (hgW₁_dom hu.1)
          obtain ⟨Ygv, hYgv⟩ := Option.isSome_iff_exists.mp (hgW₁_dom hv.1)
          have hgz_Ygu : g z ∈ (Ygu : Set VStar) := by
            obtain ⟨X, hX, hmem⟩ := (hstar z u hz₁ hu.1).mp ⟨Xu, hXu, hz.1⟩
            exact Option.some.inj (hYgu.symm.trans hX) ▸ hmem
          have hgz_nYgv : g z ∉ (Ygv : Set VStar) := by
            intro hmem
            obtain ⟨X, hX, hzXv⟩ := (hstar z v hz₁ hv.1).mpr ⟨Ygv, hYgv, hmem⟩
            exact hz.2 (Option.some.inj (hXv.symm.trans hX) ▸ hzXv)
          exact mem_delta_of_diff hu.2 hv.2 hYgu hYgv ⟨hgz_Ygu, hgz_nYgv⟩
        · intro u v Xu Xv A B hu hXu hXv hA hB heq
          have hA₁ : (A : Set VStar) ⊆ W₁ := fun a ha ↦ (hA ha).1
          have hB₁ : (B : Set VStar) ⊆ W₁ := fun b hb ↦ (hB hb).1
          have hv₁ : v ∈ W₁ := mem_delta_of_mod A B hu.1 hXu hXv hA₁ hB₁ heq
          refine ⟨hv₁, ?_⟩
          obtain ⟨Ygu, hYgu⟩ := Option.isSome_iff_exists.mp (hgW₁_dom hu.1)
          obtain ⟨Ygv, hYgv⟩ := Option.isSome_iff_exists.mp (hgW₁_dom hv₁)
          have hA' : (A.image g : Set VStar) ⊆ DeltaList τ (ys ++ [g a]) := by
            simp only [Finset.coe_image, Set.image_subset_iff]
            exact fun x hx ↦ (hA hx).2
          have hB' : (B.image g : Set VStar) ⊆ DeltaList τ (ys ++ [g a]) := by
            simp only [Finset.coe_image, Set.image_subset_iff]
            exact fun x hx ↦ (hB hx).2
          exact mem_delta_of_mod (A.image g) (B.image g) hu.2 hYgu hYgv hA' hB'
            (hmod_g A B hu.1 hv₁ hXu hXv hA₁ hB₁ heq hYgu hYgv)
      exact (hsub hx).2
    have hgW₁_closed :
        DeltaList τ (ys ++ [g a]) ⊆ g '' W₁ ∧ Good1 τ (ys ++ [g a]) := by
      have hsub : DeltaList τ (ys ++ [g a]) ⊆ g '' W₁ := by
        refine delta_subset_of_closed (fun y hy ↦ ?_) ?_ ?_
        · simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hW₀'_sub_gW₁ (mem_deltaList_of_mem hy)
          · exact ⟨a, ha₁, rfl⟩
        · rintro _ _ y Y₁ Y₂ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hY₁ hY₂ hy
          have hy_in : y ∈ g '' W₁ := by
            by_contra hny
            exact hy.2 ((hsymm_w₀ hv hY₂ y hny).mpr ((hsymm_w₀ hu hY₁ y hny).mp hy.1))
          obtain ⟨t, ht, rfl⟩ := hy_in
          obtain ⟨Xu, hXu⟩ := ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hu)
          obtain ⟨Xv, hXv⟩ := ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hv)
          have htXu : t ∈ (Xu : Set VStar) := by
            obtain ⟨X, hX, hmem⟩ := (hstar t u ht hu).mpr ⟨Y₁, hY₁, hy.1⟩
            exact Option.some.inj (hXu.symm.trans hX) ▸ hmem
          have htXv : t ∉ (Xv : Set VStar) := by
            intro hmem
            obtain ⟨X, hX, hgt⟩ := (hstar t v ht hv).mp ⟨Xv, hXv, hmem⟩
            exact hy.2 (Option.some.inj (hY₂.symm.trans hX) ▸ hgt)
          exact ⟨t, mem_delta_of_diff hu hv hXu hXv ⟨htXu, htXv⟩, rfl⟩
        · rintro _ y₂ Y₁ Y₂ A' B' ⟨u, hu, rfl⟩ hY₁ hY₂ hA' hB' heq
          have hA_ex : ∃ A : Finset VStar, (A : Set VStar) ⊆ W₁ ∧ A.image g = A' := by
            have hAsub' : (A' : Set VStar) ⊆ g '' W₁ := hA'
            choose pre hpre using fun z : A' ↦ hAsub' z.2
            refine ⟨A'.attach.image pre, ?_, ?_⟩
            · intro x hx
              simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
                Subtype.exists] at hx
              obtain ⟨z, hz, rfl⟩ := hx
              exact (hpre ⟨z, hz⟩).1
            · ext z
              simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              refine ⟨?_, fun hz ↦ ⟨pre ⟨z, hz⟩, ⟨z, hz, rfl⟩, (hpre ⟨z, hz⟩).2⟩⟩
              rintro ⟨_, ⟨w, hw, heqw0⟩, heqw⟩
              subst heqw0
              exact heqw ▸ ((hpre ⟨w, hw⟩).2 ▸ hw)
          have hB_ex : ∃ B : Finset VStar, (B : Set VStar) ⊆ W₁ ∧ B.image g = B' := by
            have hBsub' : (B' : Set VStar) ⊆ g '' W₁ := hB'
            choose pre hpre using fun z : B' ↦ hBsub' z.2
            refine ⟨B'.attach.image pre, ?_, ?_⟩
            · intro x hx
              simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
                Subtype.exists] at hx
              obtain ⟨z, hz, rfl⟩ := hx
              exact (hpre ⟨z, hz⟩).1
            · ext z
              simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              refine ⟨?_, fun hz ↦ ⟨pre ⟨z, hz⟩, ⟨z, hz, rfl⟩, (hpre ⟨z, hz⟩).2⟩⟩
              rintro ⟨_, ⟨w, hw, heqw0⟩, heqw⟩
              subst heqw0
              exact heqw ▸ ((hpre ⟨w, hw⟩).2 ▸ hw)
          obtain ⟨A, hA_subW, rfl⟩ := hA_ex
          obtain ⟨B, hB_subW, rfl⟩ := hB_ex
          obtain ⟨Xu, hXu⟩ := ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hu)
          obtain ⟨v, hv, Xv, hXv, heqv⟩ := ha.2 A B hu hXu hA_subW hB_subW
          obtain ⟨Ygv, hYgv⟩ := Option.isSome_iff_exists.mp (hgW₁_dom hv)
          have hmod := hmod_g A B hu hv hXu hXv hA_subW hB_subW heqv hY₁ hYgv
          have hY_eq : Ygv = Y₂ := SetLike.coe_injective (hmod.trans heq.symm)
          have hy₂_eq : y₂ = g v := τ.injOn_dom hY₂ (hY_eq ▸ hYgv)
          exact ⟨v, hv, hy₂_eq.symm⟩
      have hΔ_eq : DeltaList τ (ys ++ [g a]) = g '' W₁ := Set.Subset.antisymm hsub hgW₁_sub_Δ
      refine ⟨hsub, ?_, ?_⟩
      · intro y hy
        rw [hΔ_eq] at hy
        obtain ⟨w, hw, rfl⟩ := hy
        exact hgW₁_dom hw
      · intro y₁ Y₁ A' B' hy₁ hY₁ hA' hB'
        rw [hΔ_eq] at hy₁ hA' hB' ⊢
        obtain ⟨u, hu, hy₁_eq⟩ := hy₁
        subst hy₁_eq
        have hA_ex : ∃ A : Finset VStar, (A : Set VStar) ⊆ W₁ ∧ A.image g = A' := by
          choose pre hpre using fun z : A' ↦ hA' z.2
          refine ⟨A'.attach.image pre, ?_, ?_⟩
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
              Subtype.exists] at hx
            obtain ⟨z, hz, rfl⟩ := hx
            exact (hpre ⟨z, hz⟩).1
          · ext z
            simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            refine ⟨?_, fun hz ↦ ⟨pre ⟨z, hz⟩, ⟨z, hz, rfl⟩, (hpre ⟨z, hz⟩).2⟩⟩
            rintro ⟨_, ⟨w, hw, heqw0⟩, heqw⟩
            subst heqw0
            exact heqw ▸ ((hpre ⟨w, hw⟩).2 ▸ hw)
        have hB_ex : ∃ B : Finset VStar, (B : Set VStar) ⊆ W₁ ∧ B.image g = B' := by
          choose pre hpre using fun z : B' ↦ hB' z.2
          refine ⟨B'.attach.image pre, ?_, ?_⟩
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
              Subtype.exists] at hx
            obtain ⟨z, hz, rfl⟩ := hx
            exact (hpre ⟨z, hz⟩).1
          · ext z
            simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            refine ⟨?_, fun hz ↦ ⟨pre ⟨z, hz⟩, ⟨z, hz, rfl⟩, (hpre ⟨z, hz⟩).2⟩⟩
            rintro ⟨_, ⟨w, hw, heqw0⟩, heqw⟩
            subst heqw0
            exact heqw ▸ ((hpre ⟨w, hw⟩).2 ▸ hw)
        obtain ⟨A, hA_subW, rfl⟩ := hA_ex
        obtain ⟨B, hB_subW, rfl⟩ := hB_ex
        obtain ⟨Xu, hXu⟩ := ForcingCond.mem_dom_iff.mp (hW₁_sub_dom hu)
        obtain ⟨v, hv, Xv, hXv, heqv⟩ := ha.2 A B hu hXu hA_subW hB_subW
        obtain ⟨Ygv, hYgv⟩ := Option.isSome_iff_exists.mp (hgW₁_dom hv)
        exact ⟨g v, ⟨v, hv, rfl⟩, Ygv, hYgv, hmod_g A B hu hv hXu hXv hA_subW hB_subW heqv hY₁ hYgv⟩
    have hfst_eq : (s ++ [(a, g a)]).map Prod.fst = xs ++ [a] := by simp [xs]
    have hsnd_eq : (s ++ [(a, g a)]).map Prod.snd = ys ++ [g a] := by simp [ys]
    have hΔ_fst : DeltaList τ ((s ++ [(a, g a)]).map Prod.fst) = W₁ := by
      rw [hfst_eq]; exact deltaList_eq_of_le_of_good1 hτle ha
    have hΔ_snd : DeltaList τ ((s ++ [(a, g a)]).map Prod.snd) = g '' W₁ := by
      rw [hsnd_eq]; exact Set.Subset.antisymm hgW₁_closed.1 hgW₁_sub_Δ
    let invFun : {y // y ∈ g '' W₁} → {x // x ∈ W₁} := fun y ↦
      ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
    let gIso : Subrel (sigmaMem τ) (· ∈ W₁) ≃r Subrel (sigmaMem τ) (· ∈ g '' W₁) :=
      { toFun := fun x ↦ ⟨g x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := invFun
        left_inv := fun x ↦ Subtype.ext <| by
          have hspec := Classical.choose_spec (⟨x.1, x.2, rfl⟩ : g x.1 ∈ g '' W₁)
          exact hg_inj hspec.1 x.2 hspec.2
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2).2
        map_rel_iff' := fun {u v} ↦ by
          change sigmaMem τ (g u.1) (g v.1) ↔ sigmaMem τ u.1 v.1
          obtain ⟨Xv, hXv⟩ := ForcingCond.mem_dom_iff.mp (hW₁_sub_dom v.2)
          have hσ_eq : sigmaMem τ u.1 v.1 ↔
              ∃ Xz : XFamily, σ.toFun v.1 = some Xz ∧ u.1 ∈ (Xz : Set VStar) := by
            simp only [sigmaMem_iff]
            refine ⟨fun ⟨X, hτX, huX⟩ ↦ ⟨Xv, hXv, ?_⟩, fun ⟨X, hσX, huX⟩ ↦ ⟨Xv, hτle hXv, ?_⟩⟩
            · exact Option.some.inj (hτX.symm.trans (hτle hXv)) ▸ huX
            · exact Option.some.inj (hσX.symm.trans hXv) ▸ huX
          rw [hσ_eq, hstar u.1 v.1 u.2 v.2]
          rfl }
    refine ⟨τ, g a, hτle, hfst_eq.symm ▸ firstLemmaGood_good1 hτle ha,
      hsnd_eq.symm ▸ hgW₁_closed.2,
      ((subrelCongr hΔ_fst).trans gIso).trans (subrelCongr hΔ_snd.symm), fun p hp hp1 ↦ ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · have hp₀ : p.1 ∈ W₀ := mem_deltaList_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
      change g p.1 = p.2
      rw [hg_W₀ hp₀]
      exact hf p hp hp₀
    · rfl

/-- One-step back-and-forth extension lemma (`Lemma SectionWDExtensionLemma`): any `Good2 σ`
sequence `s` together with an element `a` such that `s.map Prod.fst ++ [a]` is `Good1 σ` admits an
extension `τ ≤ σ` and an image `b` making `s ++ [(a, b)]` `Good2 τ`. -/
theorem sectionWDExtensionLemma (σ : ForcingCond) (s : List (VStar × VStar))
    (hs : Good2 σ s) (a : VStar) (ha : Good1 σ (s.map Prod.fst ++ [a])) :
    ∃ (τ : ForcingCond) (b : VStar), τ ≤ σ ∧ Good2 τ (s ++ [(a, b)]) := by
  by_cases hs_nil : s = []
  · subst hs_nil
    exact ⟨σ, a, le_rfl, good2_singleton_self (by simpa using ha)⟩
  · exact sectionWDExtensionLemma_nonempty σ s hs a ha hs_nil

end SectionWDExtension

section DenseFamilyG

/-- Dense extension set `\mathcal{G}(s; a)` consisting of conditions `σ` that either extend `s`
with some `(a, b)` in `Good2 σ` or block every extension `τ ≤ σ` from making `s` `Good2 τ`. -/
def gSet (s : List (VStar × VStar)) (a : VStar) : Set ForcingCond :=
  {σ | (∃ b : VStar, Good2 σ (s ++ [(a, b)])) ∨
       ¬ ∃ τ : ForcingCond, τ ≤ σ ∧ Good2 τ s}

@[simp, grind =]
theorem mem_gSet_iff {s : List (VStar × VStar)} {a : VStar} {σ : ForcingCond} :
    σ ∈ gSet s a ↔
      (∃ b : VStar, Good2 σ (s ++ [(a, b)])) ∨ ¬ ∃ τ : ForcingCond, τ ≤ σ ∧ Good2 τ s :=
  Iff.rfl

/-- Countable family `\mathcal{G}` of extension dense sets. -/
def gFamily : Set (Set ForcingCond) :=
  Set.range fun p : List (VStar × VStar) × VStar ↦ gSet p.1 p.2

/-- `\mathcal{G}` is countable. -/
theorem countable_gFamily : gFamily.Countable :=
  Set.countable_range _

/-- Each `gSet s a` is dense in `ForcingCond` (unlabelled Lemma 12 at the end of Section 2). -/
theorem isDense_gSet (s : List (VStar × VStar)) (a : VStar) : Forcing.IsDense (gSet s a) := by
  intro σ
  by_cases hex : ∃ σ' : ForcingCond, σ' ≤ σ ∧ Good2 σ' s
  · obtain ⟨σ', hσ'le, hσ'good⟩ := hex
    obtain ⟨σ'', ha_dom, hσ''le, hall_good1⟩ := zerothLemmaGood σ' a
    have hσ''good : Good2 σ'' s := firstLemmaGood_good2 hσ''le hσ'good
    have hdom_all : ∀ x ∈ s.map Prod.fst ++ [a], x ∈ σ''.dom := by
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hσ''good.1.1 (mem_deltaList_of_mem hx)
      · exact ha_dom
    obtain ⟨τ, b, hτle, hτgood⟩ :=
      sectionWDExtensionLemma σ'' s hσ''good a (hall_good1 _ hdom_all)
    exact ⟨τ, (hτle.trans hσ''le).trans hσ'le, Or.inl ⟨b, hτgood⟩⟩
  · exact ⟨σ, le_rfl, Or.inr hex⟩

/-- Unlabelled Lemma 12 at the end of Section 2 (`friedman_wd.tex`, lines 1604–1606):
`\mathcal{G}` is a countable family of dense subsets of `\mathbb{P}`. -/
theorem gFamily_countable_dense :
    gFamily.Countable ∧ ∀ D ∈ gFamily, Forcing.IsDense D := by
  refine ⟨countable_gFamily, ?_⟩
  rintro _ ⟨⟨s, a⟩, rfl⟩
  exact isDense_gSet s a

/-- Combined countable dense family `\mathcal{D} = \mathcal{T} \cup \mathcal{S} \cup
\mathcal{G}`. -/
def dFamily : Set (Set ForcingCond) :=
  tFamily ∪ sFamily ∪ gFamily

/-- `\mathcal{D}` is countable. -/
theorem countable_dFamily : dFamily.Countable :=
  (countable_tFamily.union countable_sFamily).union countable_gFamily

/-- Every set in `\mathcal{D}` is dense in `ForcingCond`. -/
theorem isDense_dFamily : ∀ D ∈ dFamily, Forcing.IsDense D := by
  rintro D ((⟨k, rfl⟩ | ⟨X, rfl⟩) | ⟨⟨s, a⟩, rfl⟩)
  · exact isDense_tSet k
  · exact isDense_sSet X
  · exact isDense_gSet s a

/-- Existence of a `\mathcal{D}`-generic filter `G` in `ForcingCond`. -/
theorem exists_generic_dFamily : ∃ G : Order.PFilter ForcingCond, G.IsGeneric dFamily := by
  obtain ⟨G, _, hG⟩ :=
    Forcing.exists_generic_pfilter dFamily countable_dFamily isDense_dFamily (⊤ : ForcingCond)
  exact ⟨G, hG⟩

end DenseFamilyG

end Papers.arxiv_2509_14222
