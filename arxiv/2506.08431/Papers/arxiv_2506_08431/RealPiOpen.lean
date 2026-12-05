module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kumar Tomar, Fahed Zulfeqarr,
   M. C. Sharma, "Softly $\pi g\widehat{D}$-Normal Spaces", arXiv:2506.08431 (v1),
   https://arxiv.org/abs/2506.08431 (DOI: 10.5281/zenodo.15551191). Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08431.GeneralizedSets
import Mathlib.Basic.Denumerable
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Every Open Set in `ℝ` is $\pi$-Open (`arXiv:2506.08431v1`)

Proves that every open subset of `ℝ` is $\pi$-open (as a union of at most four regular open
sets via a greedy 4-coloring of its countable family of connected components) and that every
closed subset of `ℝ` is $\pi$-closed.

All declarations live strictly in `namespace Papers.«arxiv-2506.08431»` and rely only on standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2506_08431

open Set TopologicalSpace

/-! ### Connected open sets in `ℝ` are regular open -/

private lemma locallyConnectedSpace_real : LocallyConnectedSpace ℝ :=
  locallyConnectedSpace_iff_connected_subsets.mpr fun _ _ hU ↦ by
    obtain ⟨l, u, hx, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    exact ⟨Ioo l u, isOpen_Ioo.mem_nhds hx, isPreconnected_Ioo, hsub⟩

private lemma isRegularOpen_of_isOpen_isPreconnected {I : Set ℝ}
    (hIo : IsOpen I) (hIc : IsPreconnected I) : IsRegularOpen I := by
  rw [isRegularOpen_iff_isOpen_and_interior_closure_subset]
  refine ⟨hIo, fun y hy ↦ by_contra fun hyI ↦ ?_⟩
  obtain ⟨a, b, ⟨hay, hyb⟩, hab⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hy)
  have hord := hIc.ordConnected
  by_cases hle : ∀ x ∈ I, y ≤ x
  · have hcl : closure I ⊆ Ici y := closure_minimal hle isClosed_Ici
    obtain ⟨z, haz, hzy⟩ := exists_between hay
    exact absurd (hcl (hab ⟨haz, hzy.trans hyb⟩)) (not_le.mpr hzy)
  · push Not at hle
    obtain ⟨x₁, hx₁, hx₁y⟩ := hle
    have hle' : ∀ x ∈ I, x ≤ y := fun x hx ↦
      le_of_not_gt fun hyx ↦ hyI (hord.out hx₁ hx ⟨hx₁y.le, hyx.le⟩)
    have hcl : closure I ⊆ Iic y := closure_minimal hle' isClosed_Iic
    obtain ⟨z, hyz, hzb⟩ := exists_between hyb
    exact absurd (hcl (hab ⟨hay.trans hyz, hzb⟩)) (not_le.mpr hyz)

/-! ### Connected components of an open set in `ℝ` -/

private abbrev OpenComp (U : Set ℝ) : Type :=
  {I : Set ℝ // ∃ x ∈ U, I = connectedComponentIn U x}

private lemma openComp_nonempty {U : Set ℝ} (c : OpenComp U) : (c : Set ℝ).Nonempty := by
  obtain ⟨x, hx, hcx⟩ := c.2; exact hcx ▸ ⟨x, mem_connectedComponentIn hx⟩

private lemma openComp_subset {U : Set ℝ} (c : OpenComp U) : (c : Set ℝ) ⊆ U := by
  obtain ⟨x, _, hcx⟩ := c.2; exact hcx ▸ connectedComponentIn_subset U x

private lemma openComp_isOpen {U : Set ℝ} (hU : IsOpen U) (c : OpenComp U) :
    IsOpen (c : Set ℝ) := by
  obtain ⟨x, _, hcx⟩ := c.2
  exact hcx ▸ @IsOpen.connectedComponentIn ℝ _ locallyConnectedSpace_real U x hU

private lemma openComp_isPreconnected {U : Set ℝ} (c : OpenComp U) :
    IsPreconnected (c : Set ℝ) := by
  obtain ⟨x, _, hcx⟩ := c.2; exact hcx ▸ isPreconnected_connectedComponentIn

private lemma openComp_isRegularOpen {U : Set ℝ} (hU : IsOpen U) (c : OpenComp U) :
    IsRegularOpen (c : Set ℝ) :=
  isRegularOpen_of_isOpen_isPreconnected (openComp_isOpen hU c) (openComp_isPreconnected c)

private lemma openComp_eq_of_inter_nonempty {U : Set ℝ} {c₁ c₂ : OpenComp U}
    (h : ((c₁ : Set ℝ) ∩ (c₂ : Set ℝ)).Nonempty) : c₁ = c₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := h
  obtain ⟨x₁, _, hx₁⟩ := c₁.2
  obtain ⟨x₂, _, hx₂⟩ := c₂.2
  rw [hx₁] at hz₁
  rw [hx₂] at hz₂
  exact Subtype.ext
    (hx₁.trans ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm |>.trans
      hx₂.symm))

private lemma exists_rat_mem_openComp {U : Set ℝ} (hU : IsOpen U) (c : OpenComp U) :
    ∃ q : ℚ, (q : ℝ) ∈ (c : Set ℝ) := by
  obtain ⟨x, hx⟩ := openComp_nonempty c
  obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((openComp_isOpen hU c).mem_nhds hx)
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (hax.trans hxb)
  exact ⟨q, hab ⟨haq, hqb⟩⟩

private lemma countable_openComp {U : Set ℝ} (hU : IsOpen U) : Countable (OpenComp U) := by
  let f : OpenComp U → ℚ := fun c ↦ (exists_rat_mem_openComp hU c).choose
  refine Function.Injective.countable (f := f) fun c₁ c₂ h ↦ openComp_eq_of_inter_nonempty ?_
  refine ⟨(f c₁ : ℝ), (exists_rat_mem_openComp hU c₁).choose_spec, ?_⟩
  rw [h]
  exact (exists_rat_mem_openComp hU c₂).choose_spec

private lemma isPiOpen_of_finite_openComp {U : Set ℝ} (hU : IsOpen U)
    (hfin : Finite (OpenComp U)) : IsPiOpen U := by
  have hfinU : (Set.univ : Set (OpenComp U)).Finite := Set.finite_univ
  refine isPiOpen_iff.mpr ⟨hfinU.toFinset.image Subtype.val, fun V hV ↦ ?_, ?_⟩
  · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hV
    exact openComp_isRegularOpen hU c
  · ext x
    simp only [Finset.mem_image, mem_iUnion, exists_prop]
    refine ⟨fun ⟨V, ⟨c, _, hVc⟩, hxV⟩ ↦ openComp_subset c (hVc ▸ hxV), fun hx ↦ ?_⟩
    refine ⟨connectedComponentIn U x, ⟨⟨connectedComponentIn U x, x, hx, rfl⟩, ?_, rfl⟩,
      mem_connectedComponentIn hx⟩
    exact hfinU.mem_toFinset.mpr (mem_univ _)

/-! ### Adjacency degree bound (≤ 2) on connected components -/

private def CompAdj {U : Set ℝ} (c d : OpenComp U) : Prop :=
  c ≠ d ∧ (closure (c : Set ℝ) ∩ closure (d : Set ℝ)).Nonempty

private lemma compAdj_symm {U : Set ℝ} {c d : OpenComp U} (h : CompAdj c d) : CompAdj d c :=
  ⟨h.1.symm, inter_comm _ _ ▸ h.2⟩

private lemma notMem_of_mem_inter_closure {U : Set ℝ} (hU : IsOpen U) {c d : OpenComp U}
    (hcd : c ≠ d) {x : ℝ} (hxd : x ∈ closure (d : Set ℝ)) : x ∉ (c : Set ℝ) := by
  intro hx
  obtain ⟨y, hyc, hyd⟩ :=
    mem_closure_iff_nhds.mp hxd (c : Set ℝ) ((openComp_isOpen hU c).mem_nhds hx)
  exact hcd (openComp_eq_of_inter_nonempty ⟨y, hyc, hyd⟩)

private lemma openComp_subset_Ioi_or_Iio {U : Set ℝ} {c : OpenComp U} {x : ℝ}
    (hx : x ∉ (c : Set ℝ)) : (c : Set ℝ) ⊆ Ioi x ∨ (c : Set ℝ) ⊆ Iio x := by
  have hord := (openComp_isPreconnected c).ordConnected
  by_cases h : ∀ y ∈ (c : Set ℝ), x < y
  · exact Or.inl h
  · push Not at h
    obtain ⟨y₁, hy₁, hy₁x⟩ := h
    refine Or.inr fun y₂ hy₂ ↦ lt_of_not_ge fun hxy₂ ↦ hx (hord.out hy₁ hy₂ ⟨hy₁x, hxy₂⟩)

private lemma not_both_subset_Ioi {U : Set ℝ} {c d : OpenComp U} (hcd : c ≠ d) {x : ℝ}
    (hxc : x ∈ closure (c : Set ℝ)) (hxd : x ∈ closure (d : Set ℝ))
    (hc : (c : Set ℝ) ⊆ Ioi x) (hd : (d : Set ℝ) ⊆ Ioi x) : False := by
  have step : ∀ {a b : OpenComp U}, a ≠ b → x ∈ closure (b : Set ℝ) →
      (a : Set ℝ) ⊆ Ioi x → ∀ u ∈ (a : Set ℝ), ∀ v ∈ (b : Set ℝ), u < v → False := by
    intro a b hab hxb ha u hu v hv huv
    have hud : u ∉ (b : Set ℝ) := fun h ↦ hab (openComp_eq_of_inter_nonempty ⟨u, hu, h⟩)
    have hb_sub : (b : Set ℝ) ⊆ Ici u := fun z hz ↦ le_of_not_gt fun hzu ↦
      hud ((openComp_isPreconnected b).ordConnected.out hz hv ⟨hzu.le, huv.le⟩)
    exact not_lt_of_ge (closure_minimal hb_sub isClosed_Ici hxb) (ha hu)
  obtain ⟨u, hu⟩ := openComp_nonempty c
  obtain ⟨v, hv⟩ := openComp_nonempty d
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact step hcd hxd hc u hu v hv huv
  · exact hcd (openComp_eq_of_inter_nonempty ⟨u, hu, hv⟩)
  · exact step hcd.symm hxc hd v hv u hu hvu

private lemma not_both_subset_Iio {U : Set ℝ} {c d : OpenComp U} (hcd : c ≠ d) {x : ℝ}
    (hxc : x ∈ closure (c : Set ℝ)) (hxd : x ∈ closure (d : Set ℝ))
    (hc : (c : Set ℝ) ⊆ Iio x) (hd : (d : Set ℝ) ⊆ Iio x) : False := by
  have step : ∀ {a b : OpenComp U}, a ≠ b → x ∈ closure (a : Set ℝ) →
      (b : Set ℝ) ⊆ Iio x → ∀ u ∈ (a : Set ℝ), ∀ v ∈ (b : Set ℝ), u < v → False := by
    intro a b hab hxa hb u hu v hv huv
    have hvc : v ∉ (a : Set ℝ) := fun h ↦ hab (openComp_eq_of_inter_nonempty ⟨v, h, hv⟩)
    have ha_sub : (a : Set ℝ) ⊆ Iic v := fun z hz ↦ le_of_not_gt fun hvz ↦
      hvc ((openComp_isPreconnected a).ordConnected.out hu hz ⟨huv.le, hvz.le⟩)
    exact not_lt_of_ge (closure_minimal ha_sub isClosed_Iic hxa) (hb hv)
  obtain ⟨u, hu⟩ := openComp_nonempty c
  obtain ⟨v, hv⟩ := openComp_nonempty d
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact step hcd hxc hd u hu v hv huv
  · exact hcd (openComp_eq_of_inter_nonempty ⟨u, hu, hv⟩)
  · exact step hcd.symm hxd hc v hv u hu hvu

private def LeftAdj {U : Set ℝ} (c d : OpenComp U) : Prop :=
  ∃ x ∈ closure (d : Set ℝ) ∩ closure (c : Set ℝ), (d : Set ℝ) ⊆ Iio x ∧ (c : Set ℝ) ⊆ Ioi x

private def RightAdj {U : Set ℝ} (c d : OpenComp U) : Prop :=
  ∃ x ∈ closure (d : Set ℝ) ∩ closure (c : Set ℝ), (d : Set ℝ) ⊆ Ioi x ∧ (c : Set ℝ) ⊆ Iio x

private lemma leftAdj_or_rightAdj_of_compAdj {U : Set ℝ} (hU : IsOpen U)
    {c d : OpenComp U} (h : CompAdj c d) : LeftAdj c d ∨ RightAdj c d := by
  obtain ⟨hcd, x, hxc, hxd⟩ := h
  have hxnc : x ∉ (c : Set ℝ) := notMem_of_mem_inter_closure hU hcd hxd
  have hxnd : x ∉ (d : Set ℝ) := notMem_of_mem_inter_closure hU hcd.symm hxc
  rcases openComp_subset_Ioi_or_Iio hxnc with hc | hc <;>
    rcases openComp_subset_Ioi_or_Iio hxnd with hd | hd
  · exact False.elim (not_both_subset_Ioi hcd hxc hxd hc hd)
  · exact Or.inl ⟨x, ⟨hxd, hxc⟩, hd, hc⟩
  · exact Or.inr ⟨x, ⟨hxd, hxc⟩, hd, hc⟩
  · exact False.elim (not_both_subset_Iio hcd hxc hxd hc hd)

private lemma leftAdj_lt_false {U : Set ℝ} {c d₁ d₂ : OpenComp U} (hne : d₁ ≠ d₂)
    (h₁ : LeftAdj c d₁) (h₂ : LeftAdj c d₂) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ (d₁ : Set ℝ)) (hu₂ : u₂ ∈ (d₂ : Set ℝ)) (hlt : u₁ < u₂) : False := by
  obtain ⟨x₁, ⟨hx₁d, hx₁c⟩, _, _⟩ := h₁
  obtain ⟨x₂, ⟨_, _⟩, hx₂d, hc_sub₂⟩ := h₂
  have hu₂d₁ : u₂ ∉ (d₁ : Set ℝ) := fun h ↦ hne (openComp_eq_of_inter_nonempty ⟨u₂, h, hu₂⟩)
  have hd₁_sub : (d₁ : Set ℝ) ⊆ Iic u₂ := fun z hz ↦ le_of_not_gt fun hu₂z ↦
    hu₂d₁ ((openComp_isPreconnected d₁).ordConnected.out hu₁ hz ⟨hlt.le, hu₂z.le⟩)
  have hx₁u₂ : x₁ ≤ u₂ := closure_minimal hd₁_sub isClosed_Iic hx₁d
  have hx₂x₁ : x₂ ≤ x₁ := closure_minimal (fun z hz ↦ (hc_sub₂ hz).le) isClosed_Ici hx₁c
  exact not_lt_of_ge (hx₂x₁.trans hx₁u₂) (hx₂d hu₂)

private lemma leftAdj_unique {U : Set ℝ} {c d₁ d₂ : OpenComp U}
    (h₁ : LeftAdj c d₁) (h₂ : LeftAdj c d₂) : d₁ = d₂ := by
  by_contra hne
  obtain ⟨u₁, hu₁⟩ := openComp_nonempty d₁
  obtain ⟨u₂, hu₂⟩ := openComp_nonempty d₂
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · exact leftAdj_lt_false hne h₁ h₂ hu₁ hu₂ hlt
  · exact hne (openComp_eq_of_inter_nonempty ⟨u₁, hu₁, hu₂⟩)
  · exact leftAdj_lt_false (Ne.symm hne) h₂ h₁ hu₂ hu₁ hgt

private lemma rightAdj_lt_false {U : Set ℝ} {c d₁ d₂ : OpenComp U} (hne : d₁ ≠ d₂)
    (h₁ : RightAdj c d₁) (h₂ : RightAdj c d₂) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ (d₁ : Set ℝ)) (hu₂ : u₂ ∈ (d₂ : Set ℝ)) (hlt : u₁ < u₂) : False := by
  obtain ⟨x₁, ⟨_, _⟩, hx₁d, hc_sub₁⟩ := h₁
  obtain ⟨x₂, ⟨hx₂d, hx₂c⟩, _, _⟩ := h₂
  have hu₁d₂ : u₁ ∉ (d₂ : Set ℝ) := fun h ↦ hne (openComp_eq_of_inter_nonempty ⟨u₁, hu₁, h⟩)
  have hd₂_sub : (d₂ : Set ℝ) ⊆ Ici u₁ := fun z hz ↦ le_of_not_gt fun hzu₁ ↦
    hu₁d₂ ((openComp_isPreconnected d₂).ordConnected.out hz hu₂ ⟨hzu₁.le, hlt.le⟩)
  have hu₁x₂ : u₁ ≤ x₂ := closure_minimal hd₂_sub isClosed_Ici hx₂d
  have hx₂x₁ : x₂ ≤ x₁ := closure_minimal (fun z hz ↦ (hc_sub₁ hz).le) isClosed_Iic hx₂c
  exact not_lt_of_ge (hu₁x₂.trans hx₂x₁) (hx₁d hu₁)

private lemma rightAdj_unique {U : Set ℝ} {c d₁ d₂ : OpenComp U}
    (h₁ : RightAdj c d₁) (h₂ : RightAdj c d₂) : d₁ = d₂ := by
  by_contra hne
  obtain ⟨u₁, hu₁⟩ := openComp_nonempty d₁
  obtain ⟨u₂, hu₂⟩ := openComp_nonempty d₂
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · exact rightAdj_lt_false hne h₁ h₂ hu₁ hu₂ hlt
  · exact hne (openComp_eq_of_inter_nonempty ⟨u₁, hu₁, hu₂⟩)
  · exact rightAdj_lt_false (Ne.symm hne) h₂ h₁ hu₂ hu₁ hgt

private lemma compAdj_le_two {U : Set ℝ} (hU : IsOpen U) (c : OpenComp U) :
    ∃ a b : OpenComp U, ∀ d : OpenComp U, CompAdj c d → d = a ∨ d = b := by
  classical
  refine ⟨if hL : ∃ d, LeftAdj c d then hL.choose else c,
    if hR : ∃ d, RightAdj c d then hR.choose else c, fun d hd ↦ ?_⟩
  rcases leftAdj_or_rightAdj_of_compAdj hU hd with hLd | hRd
  · refine Or.inl ?_
    split_ifs with hL
    · exact leftAdj_unique hLd hL.choose_spec
    · exact False.elim (hL ⟨d, hLd⟩)
  · refine Or.inr ?_
    split_ifs with hR
    · exact rightAdj_unique hRd hR.choose_spec
    · exact False.elim (hR ⟨d, hRd⟩)

/-! ### Greedy 4-coloring on `ℕ` -/

private noncomputable def pickFin4 (S : Finset (Fin 4)) : Fin 4 :=
  if h : S.Nonempty then S.min' h else 0

private lemma pickFin4_mem {S : Finset (Fin 4)} (h : S.Nonempty) : pickFin4 S ∈ S := by
  unfold pickFin4
  split_ifs
  exact Finset.min'_mem S h

private noncomputable def availColors {U : Set ℝ} (e : ℕ ≃ OpenComp U) (n : ℕ)
    (prev : ∀ m, m < n → Fin 4) : Finset (Fin 4) :=
  @Finset.filter (Fin 4)
    (fun c ↦ ∀ m (hm : m < n), CompAdj (e n) (e m) → prev m hm ≠ c)
    (Classical.decPred _) Finset.univ

private lemma mem_availColors {U : Set ℝ} {e : ℕ ≃ OpenComp U} {n : ℕ}
    {prev : ∀ m, m < n → Fin 4} {c : Fin 4} :
    c ∈ availColors e n prev ↔
      ∀ m (hm : m < n), CompAdj (e n) (e m) → prev m hm ≠ c := by
  unfold availColors
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ c)

private lemma two_le_card_availColors {U : Set ℝ} (hU : IsOpen U) (e : ℕ ≃ OpenComp U)
    (n : ℕ) (prev : ∀ m, m < n → Fin 4) : 2 ≤ (availColors e n prev).card := by
  classical
  obtain ⟨a, b, hab⟩ := compAdj_le_two hU (e n)
  let ca : Finset (Fin 4) := if h : e.symm a < n then {prev (e.symm a) h} else ∅
  let cb : Finset (Fin 4) := if h : e.symm b < n then {prev (e.symm b) h} else ∅
  have hca : ca.card ≤ 1 := by
    by_cases h : e.symm a < n <;> simp [ca, h]
  have hcb : cb.card ≤ 1 := by
    by_cases h : e.symm b < n <;> simp [cb, h]
  have hsub : Finset.univ \ (ca ∪ cb) ⊆ availColors e n prev := by
    intro c hc
    rw [Finset.mem_sdiff, Finset.mem_union] at hc
    rw [mem_availColors]
    intro m hm hadj
    rcases hab (e m) hadj with hma | hmb
    · have hma' : m = e.symm a := by simpa using congrArg e.symm hma
      subst hma'
      intro heq
      apply hc.2 (Or.inl ?_)
      simp [ca, hm, heq]
    · have hmb' : m = e.symm b := by simpa using congrArg e.symm hmb
      subst hmb'
      intro heq
      apply hc.2 (Or.inr ?_)
      simp [cb, hm, heq]
  have hcard_sdiff : 2 ≤ (Finset.univ \ (ca ∪ cb) : Finset (Fin 4)).card := by
    have hle : (ca ∪ cb).card ≤ 2 := (Finset.card_union_le ca cb).trans (Nat.add_le_add hca hcb)
    have huniv : (Finset.univ : Finset (Fin 4)).card = 4 := rfl
    rw [Finset.card_sdiff, Finset.inter_univ, huniv]
    omega
  exact hcard_sdiff.trans (Finset.card_le_card hsub)

private lemma availColors_nonempty {U : Set ℝ} (hU : IsOpen U) (e : ℕ ≃ OpenComp U)
    (n : ℕ) (prev : ∀ m, m < n → Fin 4) : (availColors e n prev).Nonempty :=
  Finset.card_pos.mp (by have := two_le_card_availColors hU e n prev; omega)

private lemma availColors_erase_nonempty {U : Set ℝ} (hU : IsOpen U) (e : ℕ ≃ OpenComp U)
    (n : ℕ) (prev : ∀ m, m < n → Fin 4) (j : Fin 4) :
    ((availColors e n prev).erase j).Nonempty := by
  classical
  refine Finset.card_pos.mp ?_
  have h1 : (availColors e n prev).card - 1 ≤ ((availColors e n prev).erase j).card :=
    Finset.pred_card_le_card_erase
  have h2 := two_le_card_availColors hU e n prev
  omega

private def satBefore {U : Set ℝ} (e : ℕ ≃ OpenComp U) (triple : ℕ → ℚ × ℚ × Fin 4)
    (n : ℕ) (prev : ∀ m, m < n → Fin 4) (k : ℕ) : Prop :=
  ∃ m : ℕ, ∃ hm : m < n, (triple k).1 < (triple k).2.1 ∧
    ((e m : Set ℝ) ∩ Ioo ((triple k).1 : ℝ) ((triple k).2.1 : ℝ)).Nonempty ∧
    prev m hm ≠ (triple k).2.2

private noncomputable def candTriples {U : Set ℝ} (e : ℕ ≃ OpenComp U)
    (triple : ℕ → ℚ × ℚ × Fin 4) (n : ℕ) (prev : ∀ m, m < n → Fin 4) : Finset ℕ :=
  @Finset.filter ℕ
    (fun k ↦ ¬ satBefore e triple n prev k ∧ (triple k).1 < (triple k).2.1 ∧
      ((e n : Set ℝ) ∩ Ioo ((triple k).1 : ℝ) ((triple k).2.1 : ℝ)).Nonempty)
    (Classical.decPred _) (Finset.range (n + 1))

private lemma mem_candTriples {U : Set ℝ} {e : ℕ ≃ OpenComp U}
    {triple : ℕ → ℚ × ℚ × Fin 4} {n : ℕ} {prev : ∀ m, m < n → Fin 4} {k : ℕ} :
    k ∈ candTriples e triple n prev ↔
      k < n + 1 ∧ ¬ satBefore e triple n prev k ∧ (triple k).1 < (triple k).2.1 ∧
        ((e n : Set ℝ) ∩ Ioo ((triple k).1 : ℝ) ((triple k).2.1 : ℝ)).Nonempty := by
  unfold candTriples
  rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_range]

private noncomputable def stepColor {U : Set ℝ} (e : ℕ ≃ OpenComp U)
    (triple : ℕ → ℚ × ℚ × Fin 4) (n : ℕ) (prev : ∀ m, m < n → Fin 4) : Fin 4 :=
  if h : (candTriples e triple n prev).Nonempty then
    pickFin4 ((availColors e n prev).erase (triple ((candTriples e triple n prev).min' h)).2.2)
  else
    pickFin4 (availColors e n prev)

private noncomputable def greedyColor {U : Set ℝ} (e : ℕ ≃ OpenComp U)
    (triple : ℕ → ℚ × ℚ × Fin 4) : ℕ → Fin 4 :=
  Nat.lt_wfRel.wf.fix (stepColor e triple)

private lemma greedyColor_eq {U : Set ℝ} (e : ℕ ≃ OpenComp U)
    (triple : ℕ → ℚ × ℚ × Fin 4) (n : ℕ) :
    greedyColor e triple n = stepColor e triple n (fun m _ ↦ greedyColor e triple m) :=
  Nat.lt_wfRel.wf.fix_eq (stepColor e triple) n

private lemma greedyColor_mem_avail {U : Set ℝ} (hU : IsOpen U) (e : ℕ ≃ OpenComp U)
    (triple : ℕ → ℚ × ℚ × Fin 4) (n : ℕ) :
    greedyColor e triple n ∈ availColors e n (fun m _ ↦ greedyColor e triple m) := by
  rw [greedyColor_eq, stepColor]
  split_ifs with h
  · exact Finset.erase_subset _ _
      (pickFin4_mem (availColors_erase_nonempty hU e n (fun m _ ↦ greedyColor e triple m) _))
  · exact pickFin4_mem (availColors_nonempty hU e n (fun m _ ↦ greedyColor e triple m))

private lemma greedyColor_adj {U : Set ℝ} (hU : IsOpen U) (e : ℕ ≃ OpenComp U)
    (triple : ℕ → ℚ × ℚ × Fin 4) {m n : ℕ} (hadj : CompAdj (e m) (e n)) :
    greedyColor e triple m ≠ greedyColor e triple n := by
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · have hmem := greedyColor_mem_avail hU e triple n
    rw [mem_availColors] at hmem
    exact hmem m hmn (compAdj_symm hadj)
  · exact False.elim (hadj.1 rfl)
  · have hmem := greedyColor_mem_avail hU e triple m
    rw [mem_availColors] at hmem
    exact (hmem n hnm hadj).symm

private lemma greedyColor_infinite_inter {U : Set ℝ} (hU : IsOpen U) (e : ℕ ≃ OpenComp U)
    (triple : ℕ → ℚ × ℚ × Fin 4) (hsurj : Function.Surjective triple)
    {p q : ℚ} (hpq : p < q) (j : Fin 4)
    (hinf : {n : ℕ | ((e n : Set ℝ) ∩ Ioo (p : ℝ) (q : ℝ)).Nonempty}.Infinite) :
    ∃ n, ((e n : Set ℝ) ∩ Ioo (p : ℝ) (q : ℝ)).Nonempty ∧ greedyColor e triple n ≠ j := by
  by_contra hAll
  push Not at hAll
  obtain ⟨k, hk⟩ := hsurj (p, q, j)
  have hnotSat : ∀ n, ¬ satBefore e triple n (fun m _ ↦ greedyColor e triple m) k := by
    rintro n ⟨m, _, _, hm_inter, hm_ne⟩
    rw [hk] at hm_inter hm_ne
    exact hm_ne (hAll m hm_inter)
  let M : Set ℕ := {n : ℕ | ((e n : Set ℝ) ∩ Ioo (p : ℝ) (q : ℝ)).Nonempty}
  let S : Set ℕ := M \ {n : ℕ | n < k}
  have hS : S.Infinite := hinf.sdiff (Set.finite_lt_nat k)
  have hkCand : ∀ n ∈ S,
      k ∈ candTriples e triple n (fun m _ ↦ greedyColor e triple m) := by
    intro n ⟨hnM, hnk⟩
    rw [mem_candTriples]
    refine ⟨Nat.lt_succ_of_le (not_lt.mp hnk), hnotSat n, ?_⟩
    rw [hk]
    exact ⟨hpq, hnM⟩
  let f : S → Finset.range (k + 1) := fun x ↦
    ⟨(candTriples e triple x.1 (fun m _ ↦ greedyColor e triple m)).min' ⟨k, hkCand x.1 x.2⟩,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.min'_le _ k (hkCand x.1 x.2)))⟩
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ hfx
    have hmin_eq :
        (candTriples e triple x₁.1 (fun m _ ↦ greedyColor e triple m)).min'
          ⟨k, hkCand x₁.1 x₁.2⟩ =
        (candTriples e triple x₂.1 (fun m _ ↦ greedyColor e triple m)).min'
          ⟨k, hkCand x₂.1 x₂.2⟩ := congrArg Subtype.val hfx
    set k' := (candTriples e triple x₁.1 (fun m _ ↦ greedyColor e triple m)).min'
      ⟨k, hkCand x₁.1 x₁.2⟩
    have step_lt : ∀ (a b : S), a.1 < b.1 →
        k' = (candTriples e triple a.1 (fun m _ ↦ greedyColor e triple m)).min'
          ⟨k, hkCand a.1 a.2⟩ →
        k' ∈ candTriples e triple b.1 (fun m _ ↦ greedyColor e triple m) → False := by
      intro a b hab ha_eq hb_mem
      have ha_mem : k' ∈ candTriples e triple a.1 (fun m _ ↦ greedyColor e triple m) :=
        ha_eq ▸ Finset.min'_mem _ ⟨k, hkCand a.1 a.2⟩
      rw [mem_candTriples] at ha_mem hb_mem
      have hcol_ne : greedyColor e triple a.1 ≠ (triple k').2.2 := by
        have hcol_eq : greedyColor e triple a.1 = pickFin4
            ((availColors e a.1 (fun m _ ↦ greedyColor e triple m)).erase (triple k').2.2) := by
          rw [greedyColor_eq, stepColor]
          split_ifs with hcand
          · rw [← ha_eq]
          · exact False.elim (hcand ⟨k, hkCand a.1 a.2⟩)
        have hmem := hcol_eq ▸
          pickFin4_mem (availColors_erase_nonempty hU e a.1
            (fun m _ ↦ greedyColor e triple m) (triple k').2.2)
        exact (Finset.mem_erase.mp hmem).1
      exact hb_mem.2.1 ⟨a.1, hab, ha_mem.2.2.1, ha_mem.2.2.2, hcol_ne⟩
    rcases lt_trichotomy x₁.1 x₂.1 with h12 | h12 | h21
    · exact False.elim (step_lt x₁ x₂ h12 rfl
        (hmin_eq ▸ Finset.min'_mem _ ⟨k, hkCand x₂.1 x₂.2⟩))
    · exact Subtype.ext h12
    · exact False.elim (step_lt x₂ x₁ h21 hmin_eq
        (Finset.min'_mem _ ⟨k, hkCand x₁.1 x₁.2⟩))
  exact hS.not_finite (Finite.of_injective f hf_inj)

/-! ### Regularity of the 4 color classes and main theorems -/

private lemma isRegularOpen_colorClass {U : Set ℝ} (hU : IsOpen U) (e : ℕ ≃ OpenComp U)
    (triple : ℕ → ℚ × ℚ × Fin 4) (hsurj : Function.Surjective triple) (j : Fin 4) :
    IsRegularOpen (⋃ n : ℕ, if greedyColor e triple n = j then (e n : Set ℝ) else ∅) := by
  classical
  set V : Set ℝ := ⋃ n : ℕ, if greedyColor e triple n = j then (e n : Set ℝ) else ∅
  have hVo : IsOpen V := isOpen_iUnion fun n ↦ by
    split_ifs
    · exact openComp_isOpen hU (e n)
    · exact isOpen_empty
  rw [isRegularOpen_iff_isOpen_and_interior_closure_subset]
  refine ⟨hVo, fun x hx ↦ ?_⟩
  obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨p, hap, hpx⟩ := exists_rat_btwn hax
  obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hxb
  have hpq : p < q := Rat.cast_lt.mp (hpx.trans hxq)
  have hIoo_sub : Ioo (p : ℝ) (q : ℝ) ⊆ closure V := (Ioo_subset_Ioo hap.le hqb.le).trans hab
  let M : Set ℕ := {n : ℕ | ((e n : Set ℝ) ∩ Ioo (p : ℝ) (q : ℝ)).Nonempty}
  have hM_col : ∀ n ∈ M, greedyColor e triple n = j := by
    intro n ⟨z, hzn, hzI⟩
    by_contra hcol
    have hWo : IsOpen ((e n : Set ℝ) ∩ Ioo (p : ℝ) (q : ℝ)) :=
      (openComp_isOpen hU (e n)).inter isOpen_Ioo
    obtain ⟨y, ⟨hyn, _⟩, hyV⟩ :=
      mem_closure_iff_nhds.mp (hIoo_sub hzI) _ (hWo.mem_nhds ⟨hzn, hzI⟩)
    obtain ⟨m, hm⟩ := mem_iUnion.mp hyV
    split_ifs at hm with hmj
    · exact hcol (e.injective (openComp_eq_of_inter_nonempty ⟨y, hyn, hm⟩) ▸ hmj)
    · exact False.elim hm
  have hM_fin : M.Finite := by
    by_contra hM_inf
    obtain ⟨n, hnM, hne⟩ := greedyColor_infinite_inter hU e triple hsurj hpq j hM_inf
    exact hne (hM_col n hnM)
  have hM_ne : M.Nonempty := by
    obtain ⟨y, hyIoo, hyV⟩ :=
      mem_closure_iff_nhds.mp (hIoo_sub ⟨hpx, hxq⟩) _ (isOpen_Ioo.mem_nhds ⟨hpx, hxq⟩)
    obtain ⟨n, hn⟩ := mem_iUnion.mp hyV
    split_ifs at hn with hnj
    · exact ⟨n, y, hn, hyIoo⟩
    · exact False.elim hn
  have hM_cover : Ioo (p : ℝ) (q : ℝ) ⊆ ⋃ n ∈ hM_fin.toFinset, closure (e n : Set ℝ) := by
    intro z hz
    by_contra hzK
    have hWo : IsOpen (Ioo (p : ℝ) (q : ℝ) ∩
        (⋃ n ∈ hM_fin.toFinset, closure (e n : Set ℝ))ᶜ) :=
      isOpen_Ioo.inter (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure).isOpen_compl
    obtain ⟨y, ⟨hyIoo, hynK⟩, hyV⟩ :=
      mem_closure_iff_nhds.mp (hIoo_sub hz) _ (hWo.mem_nhds ⟨hz, hzK⟩)
    obtain ⟨n, hn⟩ := mem_iUnion.mp hyV
    split_ifs at hn with hnj
    · exact hynK (mem_biUnion (hM_fin.mem_toFinset.mpr ⟨y, hn, hyIoo⟩) (subset_closure hn))
    · exact False.elim hn
  have hM_unique : ∀ n₁ ∈ M, ∀ n₂ ∈ M, n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂
    by_contra hne
    have hn₂F : n₂ ∈ hM_fin.toFinset.erase n₁ :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, hM_fin.mem_toFinset.mpr hn₂⟩
    let A : Set ℝ := closure (e n₁ : Set ℝ)
    let B : Set ℝ := ⋃ m ∈ hM_fin.toFinset.erase n₁, closure (e m : Set ℝ)
    have hAB_cover : ∀ w ∈ Ioo (p : ℝ) (q : ℝ), w ∈ A ∨ w ∈ B := by
      intro w hw
      obtain ⟨m, hmF, hwm⟩ := mem_iUnion₂.mp (hM_cover hw)
      by_cases hmn₁ : m = n₁
      · exact Or.inl (by dsimp [A]; rw [← hmn₁]; exact hwm)
      · exact Or.inr (mem_iUnion₂.mpr ⟨m, Finset.mem_erase.mpr ⟨hmn₁, hmF⟩, hwm⟩)
    have hAB_disj : ∀ w ∈ Ioo (p : ℝ) (q : ℝ), ¬ (w ∈ A ∧ w ∈ B) := by
      rintro w _ ⟨hwA, hwB⟩
      obtain ⟨m, hmF, hwm⟩ := mem_iUnion₂.mp hwB
      rw [Finset.mem_erase] at hmF
      have hadj : CompAdj (e n₁) (e m) := ⟨e.injective.ne hmF.1.symm, ⟨w, hwA, hwm⟩⟩
      exact greedyColor_adj hU e triple hadj
        ((hM_col n₁ hn₁).trans (hM_col m (hM_fin.mem_toFinset.mp hmF.2)).symm)
    have hu : IsOpen (Ioo (p : ℝ) (q : ℝ) ∩ Aᶜ) :=
      isOpen_Ioo.inter isClosed_closure.isOpen_compl
    have hv : IsOpen (Ioo (p : ℝ) (q : ℝ) ∩ Bᶜ) :=
      isOpen_Ioo.inter (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure).isOpen_compl
    have huv : Disjoint (Ioo (p : ℝ) (q : ℝ) ∩ Aᶜ) (Ioo (p : ℝ) (q : ℝ) ∩ Bᶜ) := by
      rw [Set.disjoint_iff]
      rintro w ⟨⟨hwI, hwA⟩, ⟨_, hwB⟩⟩
      rcases hAB_cover w hwI with h | h <;> contradiction
    have hsuv : Ioo (p : ℝ) (q : ℝ) ⊆ (Ioo (p : ℝ) (q : ℝ) ∩ Aᶜ) ∪ (Ioo (p : ℝ) (q : ℝ) ∩ Bᶜ) := by
      intro w hwI
      by_cases hwA : w ∈ A
      · exact Or.inr ⟨hwI, fun hwB ↦ hAB_disj w hwI ⟨hwA, hwB⟩⟩
      · exact Or.inl ⟨hwI, hwA⟩
    have hsu : (Ioo (p : ℝ) (q : ℝ) ∩ (Ioo (p : ℝ) (q : ℝ) ∩ Aᶜ)).Nonempty := by
      obtain ⟨y₂, hy₂e, hy₂I⟩ := hn₂
      have hy₂B : y₂ ∈ B := mem_iUnion₂.mpr ⟨n₂, hn₂F, subset_closure hy₂e⟩
      exact ⟨y₂, hy₂I, hy₂I, fun hy₂A ↦ hAB_disj y₂ hy₂I ⟨hy₂A, hy₂B⟩⟩
    have hsub_u := isPreconnected_Ioo.subset_left_of_subset_union hu hv huv hsuv hsu
    obtain ⟨y₁, hy₁e, hy₁I⟩ := hn₁
    exact (hsub_u hy₁I).2 (subset_closure hy₁e)
  obtain ⟨n₀, hn₀⟩ := hM_ne
  have hF_eq : hM_fin.toFinset = {n₀} := Finset.ext fun m ↦ by
    rw [hM_fin.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun hm ↦ hM_unique m hm n₀ hn₀, fun h ↦ h ▸ hn₀⟩
  have hIoo_cl : Ioo (p : ℝ) (q : ℝ) ⊆ closure (e n₀ : Set ℝ) := fun z hz ↦ by
    simpa [hF_eq] using hM_cover hz
  have hx_int : x ∈ interior (closure (e n₀ : Set ℝ)) :=
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hpx, hxq⟩) hIoo_cl)
  rw [(openComp_isRegularOpen hU (e n₀)).interior_closure] at hx_int
  exact mem_iUnion.mpr ⟨n₀, by split_ifs with h; exacts [hx_int, False.elim (h (hM_col n₀ hn₀))]⟩

/-- Every open subset of `ℝ` is $\pi$-open. -/
theorem isPiOpen_of_isOpen_real {U : Set ℝ} (hU : IsOpen U) : IsPiOpen U := by
  rcases finite_or_infinite (OpenComp U) with hfin | hinf
  · exact isPiOpen_of_finite_openComp hU hfin
  · have : Countable (OpenComp U) := countable_openComp hU
    let e : ℕ ≃ OpenComp U := (@Denumerable.eqv _
      (@Denumerable.ofEncodableOfInfinite _ (Encodable.ofCountable _) hinf)).symm
    obtain ⟨triple, hsurj⟩ := exists_surjective_nat (ℚ × ℚ × Fin 4)
    let V : Fin 4 → Set ℝ := fun j ↦
      ⋃ n : ℕ, if greedyColor e triple n = j then (e n : Set ℝ) else ∅
    have hV : ∀ j : Fin 4, IsRegularOpen (V j) :=
      fun j ↦ isRegularOpen_colorClass hU e triple hsurj j
    have hU_eq : V 0 ∪ V 1 ∪ V 2 ∪ V 3 = U := by
      ext x
      simp only [V, mem_union, mem_iUnion]
      constructor
      · rintro (((⟨n, hn⟩ | ⟨n, hn⟩) | ⟨n, hn⟩) | ⟨n, hn⟩) <;>
          (split_ifs at hn; exact openComp_subset (e n) hn; exact False.elim hn)
      · intro hx
        let c : OpenComp U := ⟨connectedComponentIn U x, x, hx, rfl⟩
        let n : ℕ := e.symm c
        have hxn : x ∈ (e n : Set ℝ) := by simp [n, c, mem_connectedComponentIn hx]
        match hj : greedyColor e triple n with
        | ⟨0, _⟩ => exact Or.inl (Or.inl (Or.inl ⟨n, by simp [hj, hxn]⟩))
        | ⟨1, _⟩ => exact Or.inl (Or.inl (Or.inr ⟨n, by simp [hj, hxn]⟩))
        | ⟨2, _⟩ => exact Or.inl (Or.inr ⟨n, by simp [hj, hxn]⟩)
        | ⟨3, _⟩ => exact Or.inr ⟨n, by simp [hj, hxn]⟩
    rw [← hU_eq]
    exact (((isPiOpen_of_isRegularOpen (hV 0)).union (isPiOpen_of_isRegularOpen (hV 1))).union
      (isPiOpen_of_isRegularOpen (hV 2))).union (isPiOpen_of_isRegularOpen (hV 3))

/-- Every closed subset of `ℝ` is $\pi$-closed. -/
theorem isPiClosed_of_isClosed_real {F : Set ℝ} (hF : IsClosed F) : IsPiClosed F :=
  isPiClosed_iff.mpr (isPiOpen_of_isOpen_real hF.isOpen_compl)

end Papers.arxiv_2506_08431
