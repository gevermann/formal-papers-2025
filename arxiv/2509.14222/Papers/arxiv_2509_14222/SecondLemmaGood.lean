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

public import Papers.arxiv_2509_14222.GoodDelta

/-!
# Stratified Closure and Pairwise `Good2` Equivalence (`SecondLemmaGood`)

This module formalizes the stratified finite approximation $\Delta(\sigma, k; z)$ (`deltaStrat`)
for singleton `Good1` generators, Claims (1)–(4), exhaustion of $\Delta(\sigma; [z])$, and
`secondLemmaGood` (`Lemma SecondLemmaGood` of `arXiv:2509.14222`), proving that any two `Good1 σ`
singletons form a `Good2 σ` pair.

## Main declarations

- `Papers.arxiv_2509_14222.deltaStrat`: stratified closure $\Delta(\sigma, k; z)$.
- `Papers.arxiv_2509_14222.deltaStrat_claim1`, `deltaStrat_claim2`, `deltaStrat_claim3`,
  `deltaStrat_claim4`: the four structural claims for $\Delta(\sigma, k; z)$.
- `Papers.arxiv_2509_14222.deltaList_singleton_eq_iUnion_deltaStrat`: exhaustion
  $\Delta(\sigma; [z]) = \bigcup_{k \in \omega} \Delta(\sigma, k; z)$.
- `Papers.arxiv_2509_14222.secondLemmaGood`: proof of `Lemma SecondLemmaGood`.
-/

@[expose] public section

namespace Papers.arxiv_2509_14222

section StratifiedClosure

/-- Stratified closure `\Delta(\sigma, k; z)` by recursion on `k : ℕ`: starting at `{z}`, each
step adds every `v ∈ dom(σ)` with `σ(v) = σ(z) \ A` for some `A ⊆ \Delta(σ, k; z)`. -/
def deltaStrat (σ : ForcingCond) (z : VStar) : ℕ → Set VStar
  | 0 => {z}
  | k + 1 =>
    deltaStrat σ z k ∪
      {v : VStar | ∃ A : Set VStar, A ⊆ deltaStrat σ z k ∧
        ∃ Xv Xz : XFamily, σ.toFun v = some Xv ∧ σ.toFun z = some Xz ∧
          (Xv : Set VStar) = (Xz : Set VStar) \ A}

@[simp]
theorem deltaStrat_zero (σ : ForcingCond) (z : VStar) :
    deltaStrat σ z 0 = {z} := rfl

theorem deltaStrat_subset_succ (σ : ForcingCond) (z : VStar) (k : ℕ) :
    deltaStrat σ z k ⊆ deltaStrat σ z (k + 1) :=
  Set.subset_union_left

theorem deltaStrat_mono {σ : ForcingCond} {z : VStar} {m n : ℕ} (hmn : m ≤ n) :
    deltaStrat σ z m ⊆ deltaStrat σ z n := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (deltaStrat_subset_succ σ z _)

theorem mem_deltaStrat_self (σ : ForcingCond) (z : VStar) (k : ℕ) :
    z ∈ deltaStrat σ z k :=
  deltaStrat_mono (Nat.zero_le k) (by simp)

/-- Finiteness of each stratum `deltaStrat σ z k`. -/
theorem deltaStrat_finite (σ : ForcingCond) (z : VStar) (k : ℕ) :
    (deltaStrat σ z k).Finite := by
  classical
  induction k with
  | zero => exact Set.finite_singleton z
  | succ k ih =>
    refine ih.union ?_
    let S := ih.toFinset
    let f : {v : VStar // v ∈ {v : VStar | ∃ A : Set VStar, A ⊆ deltaStrat σ z k ∧
        ∃ Xv Xz : XFamily, σ.toFun v = some Xv ∧ σ.toFun z = some Xz ∧
          (Xv : Set VStar) = (Xz : Set VStar) \ A}} → Finset VStar := fun v ↦
      S.filter fun a ↦ ∃ Xv : XFamily, σ.toFun v.1 = some Xv ∧ a ∉ (Xv : Set VStar)
    have hfinj : Function.Injective f := by
      rintro ⟨v₁, A₁, hA₁, Xv₁, Xz₁, hv₁, hz₁, heq₁⟩
             ⟨v₂, A₂, hA₂, Xv₂, Xz₂, hv₂, hz₂, heq₂⟩ hfeq
      have hXz : Xz₁ = Xz₂ := Option.some.inj (hz₁.symm.trans hz₂)
      subst hXz
      have hXv : Xv₁ = Xv₂ := SetLike.coe_injective <| Set.ext fun a ↦ by
        by_cases haS : a ∈ S
        · have ha_mem := Finset.ext_iff.mp hfeq a
          simp only [f, Finset.mem_filter, haS, true_and] at ha_mem
          constructor
          · intro ha₁
            by_contra ha₂
            obtain ⟨Xv₂', hv₂', hna⟩ := ha_mem.mpr ⟨Xv₂, hv₂, ha₂⟩
            have : Xv₁ = Xv₂' := Option.some.inj (hv₁.symm.trans hv₂')
            exact hna (this ▸ ha₁)
          · intro ha₂
            by_contra ha₁
            obtain ⟨Xv₁', hv₁', hna⟩ := ha_mem.mp ⟨Xv₁, hv₁, ha₁⟩
            have : Xv₂ = Xv₁' := Option.some.inj (hv₂.symm.trans hv₁')
            exact hna (this ▸ ha₂)
        · have haΔ : a ∉ deltaStrat σ z k := fun h ↦ haS (ih.mem_toFinset.mpr h)
          have ha₁ : a ∉ A₁ := fun h ↦ haΔ (hA₁ h)
          have ha₂ : a ∉ A₂ := fun h ↦ haΔ (hA₂ h)
          rw [heq₁, heq₂]
          simp [ha₁, ha₂]
      exact Subtype.ext (σ.injOn_dom hv₁ (hXv ▸ hv₂))
    let f' : {v : VStar // v ∈ {v : VStar | ∃ A : Set VStar, A ⊆ deltaStrat σ z k ∧
        ∃ Xv Xz : XFamily, σ.toFun v = some Xv ∧ σ.toFun z = some Xz ∧
          (Xv : Set VStar) = (Xz : Set VStar) \ A}} → S.powerset := fun v ↦
      ⟨f v, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    have _ : Finite {v : VStar // v ∈ {v : VStar | ∃ A : Set VStar, A ⊆ deltaStrat σ z k ∧
        ∃ Xv Xz : XFamily, σ.toFun v = some Xv ∧ σ.toFun z = some Xz ∧
          (Xv : Set VStar) = (Xz : Set VStar) \ A}} :=
      Finite.of_injective f' fun v₁ v₂ h ↦ hfinj (congrArg Subtype.val h)
    exact Set.toFinite _

/-- Every stratum `deltaStrat σ z k` lies inside `\Delta(σ; [z])`. -/
theorem deltaStrat_subset_deltaList (σ : ForcingCond) (z : VStar) (k : ℕ) :
    deltaStrat σ z k ⊆ DeltaList σ [z] := by
  classical
  induction k with
  | zero =>
    intro x hx
    simp only [deltaStrat_zero, Set.mem_singleton_iff] at hx
    subst hx
    exact mem_deltaList_of_mem (List.mem_singleton.mpr rfl)
  | succ k ih =>
    rintro v (hv | ⟨A, hA, Xv, Xz, hv, hz, heq⟩)
    · exact ih hv
    · have hAfin : A.Finite := (deltaStrat_finite σ z k).subset hA
      have hAsub : (hAfin.toFinset : Set VStar) ⊆ DeltaList σ [z] := by
        intro a ha
        exact ih (hA (hAfin.mem_toFinset.mp ha))
      refine mem_delta_of_mod hAfin.toFinset ∅
        (mem_deltaList_of_mem (List.mem_singleton.mpr rfl)) hz hv hAsub (by simp) ?_
      simp [heq, hAfin.coe_toFinset]

/-- Claim (1) of `SecondLemmaGood`: when `[z]` is `Good1 σ`, `deltaStrat σ z k ⊆ σ(z)` and
`σ(u) ⊆ σ(z)` for every `u ∈ deltaStrat σ z k`. -/
theorem deltaStrat_claim1 {σ : ForcingCond} {z : VStar} (hgood : Good1 σ [z])
    {Xz : XFamily} (hz : σ.toFun z = some Xz) (k : ℕ) :
    deltaStrat σ z k ⊆ (Xz : Set VStar) ∧
      ∀ ⦃u : VStar⦄ ⦃Xu : XFamily⦄, u ∈ deltaStrat σ z k → σ.toFun u = some Xu →
        (Xu : Set VStar) ⊆ (Xz : Set VStar) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro u hu
      simp only [deltaStrat_zero, Set.mem_singleton_iff] at hu
      subst hu
      exact σ.self_mem hz
    · intro u Xu hu hXu
      simp only [deltaStrat_zero, Set.mem_singleton_iff] at hu
      subst hu
      have hX : Xu = Xz := Option.some.inj (hXu.symm.trans hz)
      exact hX ▸ Set.Subset.rfl
  | succ k ih =>
    constructor
    · rintro u (hu | ⟨A, _, Xu, Xz', hu, hz', heq⟩)
      · exact ih.1 hu
      · have hXz' : Xz' = Xz := Option.some.inj (hz'.symm.trans hz)
        have hsub : (Xu : Set VStar) ⊆ (Xz : Set VStar) := by
          rw [heq, hXz']
          exact Set.sdiff_subset
        exact hsub (σ.self_mem hu)
    · intro u Xu hu hXu
      rcases hu with hu | ⟨A, _, Xu', Xz', hu', hz', heq⟩
      · exact ih.2 hu hXu
      · have hXu_eq : Xu = Xu' := Option.some.inj (hXu.symm.trans hu')
        have hXz_eq : Xz' = Xz := Option.some.inj (hz'.symm.trans hz)
        rw [hXu_eq, heq, hXz_eq]
        exact Set.sdiff_subset

/-- Claim (2) of `SecondLemmaGood`: `σ(s) \ σ(t) ⊆ deltaStrat σ z k` for all
`s, t ∈ deltaStrat σ z k`. -/
theorem deltaStrat_claim2 {σ : ForcingCond} {z : VStar} (hgood : Good1 σ [z])
    {Xz : XFamily} (hz : σ.toFun z = some Xz) (k : ℕ) :
    ∀ ⦃s t : VStar⦄ ⦃Xs Xt : XFamily⦄,
      s ∈ deltaStrat σ z k → t ∈ deltaStrat σ z k →
      σ.toFun s = some Xs → σ.toFun t = some Xt →
      (Xs : Set VStar) \ (Xt : Set VStar) ⊆ deltaStrat σ z k := by
  induction k with
  | zero =>
    intro s t Xs Xt hs ht hXs hXt
    simp only [deltaStrat_zero, Set.mem_singleton_iff] at hs ht
    subst hs; subst ht
    have hX : Xs = Xt := Option.some.inj (hXs.symm.trans hXt)
    subst hX
    simp
  | succ k ih =>
    intro s t Xs Xt hs ht hXs hXt
    rcases hs with hs | ⟨As, hAs, Xs', Xz', hs', hzs, heqs⟩ <;>
      rcases ht with ht | ⟨At, hAt, Xt', Xzt, ht', hzt, heqt⟩
    · exact (ih hs ht hXs hXt).trans (deltaStrat_subset_succ σ z k)
    · have hXt_eq : Xt = Xt' := Option.some.inj (hXt.symm.trans ht')
      have hXz_eq : Xzt = Xz := Option.some.inj (hzt.symm.trans hz)
      intro x ⟨hxXs, hnxXt⟩
      rw [hXt_eq, heqt, hXz_eq, Set.mem_sdiff, not_and, not_not] at hnxXt
      by_cases hxXz : x ∈ (Xz : Set VStar)
      · exact Or.inl (hAt (hnxXt hxXz))
      · exact Or.inl (ih hs (mem_deltaStrat_self σ z k) hXs hz ⟨hxXs, hxXz⟩)
    · have hXs_eq : Xs = Xs' := Option.some.inj (hXs.symm.trans hs')
      have hXz_eq : Xz' = Xz := Option.some.inj (hzs.symm.trans hz)
      intro x ⟨hxXs, hnxXt⟩
      have hxXz : x ∈ (Xz : Set VStar) := by
        rw [hXs_eq, heqs, hXz_eq] at hxXs
        exact hxXs.1
      exact Or.inl (ih (mem_deltaStrat_self σ z k) ht hz hXt ⟨hxXz, hnxXt⟩)
    · have hXs_eq : Xs = Xs' := Option.some.inj (hXs.symm.trans hs')
      have hXt_eq : Xt = Xt' := Option.some.inj (hXt.symm.trans ht')
      have hXzs_eq : Xz' = Xz := Option.some.inj (hzs.symm.trans hz)
      have hXzt_eq : Xzt = Xz := Option.some.inj (hzt.symm.trans hz)
      intro x ⟨hxXs, hnxXt⟩
      have hxXz : x ∈ (Xz : Set VStar) := by
        rw [hXs_eq, heqs, hXzs_eq] at hxXs
        exact hxXs.1
      rw [hXt_eq, heqt, hXzt_eq, Set.mem_sdiff, not_and, not_not] at hnxXt
      exact Or.inl (hAt (hnxXt hxXz))

/-- Claim (3) of `SecondLemmaGood`: any finite modification `(σ(u) \ A) ∪ B` using `u, A, B` in
`deltaStrat σ z k` is realized inside `deltaStrat σ z (k + 1)`. -/
theorem deltaStrat_claim3 {σ : ForcingCond} {z : VStar} (hgood : Good1 σ [z])
    {Xz : XFamily} (hz : σ.toFun z = some Xz) {k : ℕ}
    {u : VStar} {Xu : XFamily} (hu : u ∈ deltaStrat σ z k) (hXu : σ.toFun u = some Xu)
    (A B : Finset VStar) (hA : (A : Set VStar) ⊆ deltaStrat σ z k)
    (hB : (B : Set VStar) ⊆ deltaStrat σ z k) :
    ∃ v ∈ deltaStrat σ z (k + 1), ∃ Xv : XFamily, σ.toFun v = some Xv ∧
      (Xv : Set VStar) = ((Xu : Set VStar) \ (A : Set VStar)) ∪ (B : Set VStar) := by
  classical
  have hDfin : ((Xz : Set VStar) \ (Xu : Set VStar)).Finite := sdiff_finite_xFamily Xz Xu
  have hDsub : (Xz : Set VStar) \ (Xu : Set VStar) ⊆ deltaStrat σ z k :=
    deltaStrat_claim2 hgood hz k (mem_deltaStrat_self σ z k) hu hz hXu
  let Cfin : Finset VStar := (A ∪ hDfin.toFinset) \ B
  have hCsub_strat : (Cfin : Set VStar) ⊆ deltaStrat σ z k := by
    intro x hx
    simp only [Cfin, Finset.coe_sdiff, Finset.coe_union, Set.mem_sdiff, Set.mem_union] at hx
    rcases hx.1 with hxA | hxD
    · exact hA hxA
    · exact hDsub (hDfin.mem_toFinset.mp hxD)
  have hCsub_Δ : (Cfin : Set VStar) ⊆ DeltaList σ [z] :=
    hCsub_strat.trans (deltaStrat_subset_deltaList σ z k)
  obtain ⟨v, _, Xv, hv, heq⟩ :=
    hgood.2 Cfin ∅ (mem_deltaList_of_mem (xs := [z]) (by simp)) hz hCsub_Δ (by simp)
  have hXu_sub : (Xu : Set VStar) ⊆ (Xz : Set VStar) :=
    (deltaStrat_claim1 hgood hz k).2 hu hXu
  have hB_sub : (B : Set VStar) ⊆ (Xz : Set VStar) :=
    hB.trans (deltaStrat_claim1 hgood hz k).1
  have heq_set : (Xv : Set VStar) = ((Xu : Set VStar) \ (A : Set VStar)) ∪ (B : Set VStar) := by
    rw [heq]
    ext x
    simp only [Finset.coe_empty, Set.union_empty, Set.mem_sdiff, Set.mem_union, Cfin,
      Finset.coe_sdiff, Finset.coe_union, Set.Finite.mem_toFinset, Finset.mem_coe, not_and]
    constructor
    · rintro ⟨hxXz, hnxC⟩
      by_cases hxB : x ∈ B
      · exact Or.inr hxB
      · left
        refine ⟨?_, ?_⟩
        · by_contra hnxXu
          exact hnxC (Or.inr ⟨hxXz, hnxXu⟩) hxB
        · intro hxA
          exact hnxC (Or.inl hxA) hxB
    · rintro (⟨hxXu, hnxA⟩ | hxB)
      · refine ⟨hXu_sub hxXu, fun h1 h2 ↦ ?_⟩
        rcases h1 with hxA | ⟨_, hnxXu⟩
        · exact hnxA hxA
        · exact hnxXu hxXu
      · exact ⟨hB_sub hxB, fun _ hxnb ↦ hxnb hxB⟩
  have hv_mem : v ∈ deltaStrat σ z (k + 1) := by
    right
    refine ⟨(Cfin : Set VStar), hCsub_strat, Xv, Xz, hv, hz, ?_⟩
    simpa using heq
  exact ⟨v, hv_mem, Xv, hv, heq_set⟩

/-- Claim (4) of `SecondLemmaGood`: every new element `v ∈ \Delta(σ, k+1; z) \ \Delta(σ, k; z)`
lies in `σ(w)` for all `w ∈ \Delta(σ, k; z)`. -/
theorem deltaStrat_claim4 {σ : ForcingCond} {z : VStar} (hgood : Good1 σ [z])
    {Xz : XFamily} (hz : σ.toFun z = some Xz) {k : ℕ}
    {w : VStar} {Xw : XFamily} (hw : w ∈ deltaStrat σ z k) (hXw : σ.toFun w = some Xw)
    {v : VStar} (hv : v ∈ deltaStrat σ z (k + 1)) (hnv : v ∉ deltaStrat σ z k) :
    v ∈ (Xw : Set VStar) := by
  have hvXz : v ∈ (Xz : Set VStar) := (deltaStrat_claim1 hgood hz (k + 1)).1 hv
  by_contra hnvXw
  exact hnv (deltaStrat_claim2 hgood hz k (mem_deltaStrat_self σ z k) hw hz hXw ⟨hvXz, hnvXw⟩)

/-- Complete exhaustion `\Delta(σ; [z]) = ⋃ k : ℕ, \Delta(σ, k; z)` when `[z]` is `Good1 σ`. -/
theorem deltaList_singleton_eq_iUnion_deltaStrat {σ : ForcingCond} {z : VStar}
    (hgood : Good1 σ [z]) :
    DeltaList σ [z] = ⋃ k : ℕ, deltaStrat σ z k := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun k ↦ deltaStrat_subset_deltaList σ z k)
  obtain ⟨Xz, hz⟩ := ForcingCond.mem_dom_iff.mp
    (hgood.1 (mem_deltaList_of_mem (List.mem_singleton.mpr rfl)))
  refine delta_subset_of_closed ?_ ?_ ?_
  · intro x hx
    simp only [Set.mem_ofPred_eq, List.mem_singleton] at hx
    subst hx
    exact Set.mem_iUnion.mpr ⟨0, by simp⟩
  · intro u v x Xu Xv hu hv hXu hXv hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hu
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
    exact Set.mem_iUnion.mpr ⟨max m n, deltaStrat_claim2 hgood hz (max m n)
      (deltaStrat_mono (le_max_left m n) hm) (deltaStrat_mono (le_max_right m n) hn)
      hXu hXv hx⟩
  · intro u v Xu Xv A B hu hXu hXv hA hB heq
    have hex_finset : ∀ (F : Finset VStar), (F : Set VStar) ⊆ ⋃ k : ℕ, deltaStrat σ z k →
        ∃ K : ℕ, (F : Set VStar) ⊆ deltaStrat σ z K := by
      intro F hF
      induction F using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert a F _ ih =>
        obtain ⟨K₁, hK₁⟩ := ih fun y hy ↦ hF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy))
        obtain ⟨K₂, hK₂⟩ := Set.mem_iUnion.mp (hF (Finset.mem_coe.mpr (Finset.mem_insert_self a F)))
        refine ⟨max K₁ K₂, fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyF
        · exact deltaStrat_mono (le_max_right K₁ K₂) hK₂
        · exact deltaStrat_mono (le_max_left K₁ K₂) (hK₁ hyF)
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hu
    obtain ⟨kA, hkA⟩ := hex_finset A hA
    obtain ⟨kB, hkB⟩ := hex_finset B hB
    let K := max k₀ (max kA kB)
    obtain ⟨v', hv', Xv', hv'X, heq'⟩ := deltaStrat_claim3 hgood hz
      (deltaStrat_mono (le_max_left k₀ _) hk₀) hXu A B
      (hkA.trans (deltaStrat_mono ((le_max_left kA kB).trans (le_max_right k₀ _))))
      (hkB.trans (deltaStrat_mono ((le_max_right kA kB).trans (le_max_right k₀ _))))
    have hX_eq : Xv' = Xv := SetLike.coe_injective (heq'.trans heq.symm)
    have hv_eq : v = v' := σ.injOn_dom hXv (hX_eq ▸ hv'X)
    exact Set.mem_iUnion.mpr ⟨K + 1, hv_eq ▸ hv'⟩

end StratifiedClosure

section SecondLemmaGood

private def subrelCongr {r : VStar → VStar → Prop} {S T : Set VStar} (hST : S = T) :
    Subrel r (· ∈ S) ≃r Subrel r (· ∈ T) where
  toFun x := ⟨x.1, hST ▸ x.2⟩
  invFun y := ⟨y.1, hST.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private structure IsoStage (σ : ForcingCond) (x₀ y₀ : VStar) (k : ℕ) where
  toEquiv : {x // x ∈ deltaStrat σ x₀ k} ≃ {y // y ∈ deltaStrat σ y₀ k}
  map_base : ∀ hx : x₀ ∈ deltaStrat σ x₀ k, (toEquiv ⟨x₀, hx⟩).1 = y₀
  map_rel : ∀ u v : {x // x ∈ deltaStrat σ x₀ k},
    sigmaMem σ u.1 v.1 ↔ sigmaMem σ (toEquiv u).1 (toEquiv v).1

private theorem exists_nextIsoStage {σ : ForcingCond} {x₀ y₀ : VStar}
    (hx₀ : Good1 σ [x₀]) (hy₀ : Good1 σ [y₀]) (k : ℕ) (stage : IsoStage σ x₀ y₀ k) :
    ∃ next : IsoStage σ x₀ y₀ (k + 1),
      ∀ (u : VStar) (hu : u ∈ deltaStrat σ x₀ k),
        (next.toEquiv ⟨u, deltaStrat_subset_succ σ x₀ k hu⟩).1 = (stage.toEquiv ⟨u, hu⟩).1 := by
  classical
  obtain ⟨Xx₀, hx₀X⟩ := ForcingCond.mem_dom_iff.mp
    (hx₀.1 (mem_deltaList_of_mem (List.mem_singleton.mpr rfl)))
  obtain ⟨Xy₀, hy₀X⟩ := ForcingCond.mem_dom_iff.mp
    (hy₀.1 (mem_deltaList_of_mem (List.mem_singleton.mpr rfl)))
  let f := stage.toEquiv
  have hf_base : (f ⟨x₀, mem_deltaStrat_self σ x₀ k⟩).1 = y₀ :=
    stage.map_base (mem_deltaStrat_self σ x₀ k)
  have hΔx_sub_dom : ∀ {u}, u ∈ deltaStrat σ x₀ (k + 1) → u ∈ σ.dom := fun hu ↦
    hx₀.1 (deltaStrat_subset_deltaList σ x₀ (k + 1) hu)
  have hΔy_sub_dom : ∀ {w}, w ∈ deltaStrat σ y₀ (k + 1) → w ∈ σ.dom := fun hw ↦
    hy₀.1 (deltaStrat_subset_deltaList σ y₀ (k + 1) hw)
  let imageA : ∀ {v : VStar}, v ∈ deltaStrat σ x₀ (k + 1) → Finset VStar := fun {v} _ ↦
    let Xv := Classical.choose (ForcingCond.mem_dom_iff.mp (hΔx_sub_dom ‹_›))
    let Afin := (sdiff_finite_xFamily Xx₀ Xv).toFinset
    ((deltaStrat_finite σ x₀ k).toFinset.filter (fun a ↦ a ∈ Afin)).attach.image fun a ↦
      (f ⟨a.1, (deltaStrat_finite σ x₀ k).mem_toFinset.mp (Finset.mem_filter.mp a.2).1⟩).1
  have imageA_spec : ∀ {v : VStar} (hv : v ∈ deltaStrat σ x₀ (k + 1)) (hnv : v ∉ deltaStrat σ x₀ k)
      {Xv : XFamily} (hXv : σ.toFun v = some Xv),
      (imageA hv : Set VStar) ⊆ deltaStrat σ y₀ k ∧
      ∀ a : {t // t ∈ deltaStrat σ x₀ k},
        (f a).1 ∈ imageA hv ↔ a.1 ∈ (Xx₀ : Set VStar) \ (Xv : Set VStar) := by
    intro v hv hnv Xv hXv
    dsimp only [imageA]
    generalize_proofs hdom
    have hXv_eq : Classical.choose hdom = Xv :=
      Option.some.inj ((Classical.choose_spec hdom).symm.trans hXv)
    constructor
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hy
      obtain ⟨t, ht, _, rfl⟩ := hy
      exact (f ⟨t, (deltaStrat_finite σ x₀ k).mem_toFinset.mp (Finset.mem_filter.mp ht).1⟩).2
    · intro a
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_filter, Set.Finite.mem_toFinset, hXv_eq]
      constructor
      · rintro ⟨t, ⟨ht, htdiff⟩, heq⟩
        have hteq : (⟨t, ht⟩ : {x // x ∈ deltaStrat σ x₀ k}) = a := f.injective (Subtype.ext heq)
        cases hteq
        exact htdiff
      · intro hadiff
        exact ⟨a.1, ⟨a.2, hadiff⟩, rfl⟩
  have hex_target : ∀ (v : VStar) (hv : v ∈ deltaStrat σ x₀ (k + 1)) (hnv : v ∉ deltaStrat σ x₀ k),
      ∃ w ∈ deltaStrat σ y₀ (k + 1), w ∉ deltaStrat σ y₀ k ∧
        ∃ Xw : XFamily, σ.toFun w = some Xw ∧
          (Xw : Set VStar) = (Xy₀ : Set VStar) \ (imageA hv : Set VStar) := by
    intro v hv hnv
    obtain ⟨Xv, hXv⟩ := ForcingCond.mem_dom_iff.mp (hΔx_sub_dom hv)
    have hspec := imageA_spec hv hnv hXv
    obtain ⟨w, hw, Xw, hXw, heq⟩ := deltaStrat_claim3 hy₀ hy₀X
      (mem_deltaStrat_self σ y₀ k) hy₀X (imageA hv) ∅ hspec.1 (by simp)
    have heq' : (Xw : Set VStar) = (Xy₀ : Set VStar) \ (imageA hv : Set VStar) := by
      simpa using heq
    have hnw : w ∉ deltaStrat σ y₀ k := by
      intro hw_k
      let u := (f.symm ⟨w, hw_k⟩).1
      have hu_k : u ∈ deltaStrat σ x₀ k := (f.symm ⟨w, hw_k⟩).2
      obtain ⟨Xu, hXu⟩ := ForcingCond.mem_dom_iff.mp
        (hΔx_sub_dom (deltaStrat_subset_succ σ x₀ k hu_k))
      have hfu : (f ⟨u, hu_k⟩).1 = w := congrArg Subtype.val (f.apply_symm_apply ⟨w, hw_k⟩)
      have hX_eq : (Xu : Set VStar) = (Xv : Set VStar) := Set.ext fun t ↦ by
        by_cases ht : t ∈ deltaStrat σ x₀ k
        · have hrel_x₀ := stage.map_rel ⟨t, ht⟩ ⟨x₀, mem_deltaStrat_self σ x₀ k⟩
          have hrel_u := stage.map_rel ⟨t, ht⟩ ⟨u, hu_k⟩
          change sigmaMem σ t x₀ ↔ sigmaMem σ (f ⟨t, ht⟩).1
            (f ⟨x₀, mem_deltaStrat_self σ x₀ k⟩).1 at hrel_x₀
          change sigmaMem σ t u ↔ sigmaMem σ (f ⟨t, ht⟩).1 (f ⟨u, hu_k⟩).1 at hrel_u
          rw [hf_base] at hrel_x₀
          rw [hfu] at hrel_u
          have ht_Xu : t ∈ (Xu : Set VStar) ↔ sigmaMem σ t u :=
            ⟨fun h ↦ ⟨Xu, hXu, h⟩, fun ⟨X, hX, h⟩ ↦ Option.some.inj (hXu.symm.trans hX) ▸ h⟩
          have ht_Xx₀ : (f ⟨t, ht⟩).1 ∈ (Xy₀ : Set VStar) ↔ t ∈ (Xx₀ : Set VStar) := by
            constructor
            · intro h
              obtain ⟨X, hX, htX⟩ := hrel_x₀.mpr ⟨Xy₀, hy₀X, h⟩
              exact Option.some.inj (hx₀X.symm.trans hX) ▸ htX
            · intro h
              obtain ⟨X, hX, htX⟩ := hrel_x₀.mp ⟨Xx₀, hx₀X, h⟩
              exact Option.some.inj (hy₀X.symm.trans hX) ▸ htX
          have ht_Xw : t ∈ (Xu : Set VStar) ↔ (f ⟨t, ht⟩).1 ∈ (Xw : Set VStar) := by
            rw [ht_Xu]
            constructor
            · intro h
              obtain ⟨X, hX, htX⟩ := hrel_u.mp h
              exact Option.some.inj (hXw.symm.trans hX) ▸ htX
            · intro h
              exact hrel_u.mpr ⟨Xw, hXw, h⟩
          rw [ht_Xw, heq', Set.mem_sdiff, Finset.mem_coe, hspec.2 ⟨t, ht⟩, ht_Xx₀]
          have hXv_sub := (deltaStrat_claim1 hx₀ hx₀X (k + 1)).2 hv hXv
          constructor
          · rintro ⟨htXx₀, hnot⟩
            by_contra hntXv
            exact hnot ⟨htXx₀, hntXv⟩
          · intro htXv
            exact ⟨hXv_sub htXv, fun ⟨_, h⟩ ↦ h htXv⟩
        · have hXu_sub := (deltaStrat_claim1 hx₀ hx₀X k).2 hu_k hXu
          have hXu_diff := deltaStrat_claim2 hx₀ hx₀X k (mem_deltaStrat_self σ x₀ k) hu_k hx₀X hXu
          have ht_Xu : t ∈ (Xu : Set VStar) ↔ t ∈ (Xx₀ : Set VStar) :=
            ⟨fun h ↦ hXu_sub h, fun h ↦ by by_contra hnu; exact ht (hXu_diff ⟨h, hnu⟩)⟩
          have hXv_sub := (deltaStrat_claim1 hx₀ hx₀X (k + 1)).2 hv hXv
          rcases hv with hv_k | ⟨A, hA, Xv', Xz', hv', hzv, heqv⟩
          · exact absurd hv_k hnv
          · have hXv_eq : Xv = Xv' := Option.some.inj (hXv.symm.trans hv')
            have hXz_eq : Xz' = Xx₀ := Option.some.inj (hzv.symm.trans hx₀X)
            have htA : t ∉ A := fun h ↦ ht (hA h)
            have ht_Xv : t ∈ (Xv : Set VStar) ↔ t ∈ (Xx₀ : Set VStar) := by
              rw [hXv_eq, heqv, hXz_eq]; simp [htA]
            rw [ht_Xu, ht_Xv]
      exact hnv (σ.injOn_dom hXu (SetLike.coe_injective hX_eq ▸ hXv) ▸ hu_k)
    exact ⟨w, hw, hnw, Xw, hXw, heq'⟩
  let gFun : {x // x ∈ deltaStrat σ x₀ (k + 1)} → {y // y ∈ deltaStrat σ y₀ (k + 1)} :=
    fun v ↦
      if hv : v.1 ∈ deltaStrat σ x₀ k then
        ⟨(f ⟨v.1, hv⟩).1, deltaStrat_subset_succ σ y₀ k (f ⟨v.1, hv⟩).2⟩
      else
        ⟨Classical.choose (hex_target v.1 v.2 hv),
          (Classical.choose_spec (hex_target v.1 v.2 hv)).1⟩
  have hg_old : ∀ (v : VStar) (hv : v ∈ deltaStrat σ x₀ k),
      (gFun ⟨v, deltaStrat_subset_succ σ x₀ k hv⟩).1 = (f ⟨v, hv⟩).1 := fun v hv ↦ by
    simp [gFun, hv]
  have hg_new : ∀ (v : VStar) (hv : v ∈ deltaStrat σ x₀ (k + 1)) (hnv : v ∉ deltaStrat σ x₀ k),
      let w := (gFun ⟨v, hv⟩).1
      w ∈ deltaStrat σ y₀ (k + 1) ∧ w ∉ deltaStrat σ y₀ k ∧
      ∃ Xw : XFamily, σ.toFun w = some Xw ∧
        (Xw : Set VStar) = (Xy₀ : Set VStar) \ (imageA hv : Set VStar) := by
    intro v hv hnv
    simp only [gFun, hnv, ↓reduceDIte]
    exact Classical.choose_spec (hex_target v hv hnv)
  have hg_rel : ∀ u v : {x // x ∈ deltaStrat σ x₀ (k + 1)},
      sigmaMem σ u.1 v.1 ↔ sigmaMem σ (gFun u).1 (gFun v).1 := by
    intro ⟨u, hu⟩ ⟨v, hv⟩
    by_cases hv_k : v ∈ deltaStrat σ x₀ k
    · by_cases hu_k : u ∈ deltaStrat σ x₀ k
      · rw [hg_old u hu_k, hg_old v hv_k]
        exact stage.map_rel ⟨u, hu_k⟩ ⟨v, hv_k⟩
      · have hgv := hg_old v hv_k
        have hgu := hg_new u hu hu_k
        obtain ⟨Xv, hXv⟩ := ForcingCond.mem_dom_iff.mp
          (hΔx_sub_dom (deltaStrat_subset_succ σ x₀ k hv_k))
        obtain ⟨Xgv, hXgv⟩ := ForcingCond.mem_dom_iff.mp
          (hΔy_sub_dom (deltaStrat_subset_succ σ y₀ k (f ⟨v, hv_k⟩).2))
        have hu_mem : u ∈ (Xv : Set VStar) := deltaStrat_claim4 hx₀ hx₀X hv_k hXv hu hu_k
        have hgu_mem : (gFun ⟨u, hu⟩).1 ∈ (Xgv : Set VStar) :=
          deltaStrat_claim4 hy₀ hy₀X (f ⟨v, hv_k⟩).2 hXgv hgu.1 hgu.2.1
        rw [hgv]
        exact iff_of_true ⟨Xv, hXv, hu_mem⟩ ⟨Xgv, hXgv, hgu_mem⟩
    · have hgv := hg_new v hv hv_k
      obtain ⟨Xv, hXv⟩ := ForcingCond.mem_dom_iff.mp (hΔx_sub_dom hv)
      obtain ⟨Xgv, hXgv, heq_gv⟩ := hgv.2.2
      have hspec := imageA_spec hv hv_k hXv
      have hXv_sub := (deltaStrat_claim1 hx₀ hx₀X (k + 1)).2 hv hXv
      by_cases hu_k : u ∈ deltaStrat σ x₀ k
      · have hgu := hg_old u hu_k
        have hrel_x₀ := stage.map_rel ⟨u, hu_k⟩ ⟨x₀, mem_deltaStrat_self σ x₀ k⟩
        change sigmaMem σ u x₀ ↔ sigmaMem σ (f ⟨u, hu_k⟩).1
          (f ⟨x₀, mem_deltaStrat_self σ x₀ k⟩).1 at hrel_x₀
        rw [hf_base] at hrel_x₀
        rw [hgu]
        simp only [sigmaMem_iff]
        constructor
        · rintro ⟨X, hX, huX⟩
          have huXv : u ∈ (Xv : Set VStar) := Option.some.inj (hXv.symm.trans hX) ▸ huX
          have huXx₀ : u ∈ (Xx₀ : Set VStar) := hXv_sub huXv
          obtain ⟨Y, hY, hfuY⟩ := hrel_x₀.mp ⟨Xx₀, hx₀X, huXx₀⟩
          have hfuXy₀ : (f ⟨u, hu_k⟩).1 ∈ (Xy₀ : Set VStar) :=
            Option.some.inj (hy₀X.symm.trans hY) ▸ hfuY
          refine ⟨Xgv, hXgv, ?_⟩
          rw [heq_gv, Set.mem_sdiff, Finset.mem_coe, hspec.2 ⟨u, hu_k⟩]
          exact ⟨hfuXy₀, fun ⟨_, hnu⟩ ↦ hnu huXv⟩
        · rintro ⟨Y, hY, hguY⟩
          have hguXgv : (f ⟨u, hu_k⟩).1 ∈ (Xgv : Set VStar) :=
            Option.some.inj (hXgv.symm.trans hY) ▸ hguY
          rw [heq_gv, Set.mem_sdiff, Finset.mem_coe, hspec.2 ⟨u, hu_k⟩] at hguXgv
          obtain ⟨X, hX, huX⟩ := hrel_x₀.mpr ⟨Xy₀, hy₀X, hguXgv.1⟩
          have huXx₀ : u ∈ (Xx₀ : Set VStar) := Option.some.inj (hx₀X.symm.trans hX) ▸ huX
          refine ⟨Xv, hXv, ?_⟩
          by_contra hnuXv
          exact hguXgv.2 ⟨huXx₀, hnuXv⟩
      · have hgu := hg_new u hu hu_k
        have hu_mem : u ∈ (Xv : Set VStar) := by
          have huXx₀ := (deltaStrat_claim1 hx₀ hx₀X (k + 1)).1 hu
          rcases hu with hu_k' | ⟨_, _, _, _, _, _, _⟩
          · exact absurd hu_k' hu_k
          · rcases hv with hv_k' | ⟨Av, hAv, Xv', Xz', hv', hzv, heqv⟩
            · exact absurd hv_k' hv_k
            · have hXv_eq : Xv = Xv' := Option.some.inj (hXv.symm.trans hv')
              have hXz_eq : Xz' = Xx₀ := Option.some.inj (hzv.symm.trans hx₀X)
              rw [hXv_eq, heqv, hXz_eq]
              exact ⟨huXx₀, fun h ↦ hu_k (hAv h)⟩
        have hgu_mem : (gFun ⟨u, hu⟩).1 ∈ (Xgv : Set VStar) := by
          have hguXy₀ : (gFun ⟨u, hu⟩).1 ∈ (Xy₀ : Set VStar) :=
            (deltaStrat_claim1 hy₀ hy₀X (k + 1)).1 hgu.1
          rw [heq_gv]
          refine ⟨hguXy₀, fun hmem ↦ hgu.2.1 (hspec.1 hmem)⟩
        exact iff_of_true ⟨Xv, hXv, hu_mem⟩ ⟨Xgv, hXgv, hgu_mem⟩
  have hg_inj : Function.Injective gFun := by
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
    have hval : (gFun ⟨u₁, hu₁⟩).1 = (gFun ⟨u₂, hu₂⟩).1 := congrArg Subtype.val heq
    by_cases h1 : u₁ ∈ deltaStrat σ x₀ k <;> by_cases h2 : u₂ ∈ deltaStrat σ x₀ k
    · rw [hg_old u₁ h1, hg_old u₂ h2] at hval
      have hsub : (⟨u₁, h1⟩ : {x // x ∈ deltaStrat σ x₀ k}) = ⟨u₂, h2⟩ :=
        f.injective (Subtype.ext hval)
      exact Subtype.ext (congrArg Subtype.val hsub : u₁ = u₂)
    · have hg2 := hg_new u₂ hu₂ h2
      rw [hg_old u₁ h1] at hval
      exact absurd (hval ▸ (f ⟨u₁, h1⟩).2) hg2.2.1
    · have hg1 := hg_new u₁ hu₁ h1
      rw [hg_old u₂ h2] at hval
      exact absurd (hval.symm ▸ (f ⟨u₂, h2⟩).2) hg1.2.1
    · have hg1 := hg_new u₁ hu₁ h1
      have hg2 := hg_new u₂ hu₂ h2
      obtain ⟨Xw₁, hXw₁, heq₁⟩ := hg1.2.2
      obtain ⟨Xw₂, hXw₂, heq₂⟩ := hg2.2.2
      have hXw_eq : Xw₁ = Xw₂ := Option.some.inj (hXw₁.symm.trans (hval ▸ hXw₂))
      obtain ⟨Xv₁, hXv₁⟩ := ForcingCond.mem_dom_iff.mp (hΔx_sub_dom hu₁)
      obtain ⟨Xv₂, hXv₂⟩ := ForcingCond.mem_dom_iff.mp (hΔx_sub_dom hu₂)
      have hX_eq : (Xv₁ : Set VStar) = (Xv₂ : Set VStar) := Set.ext fun t ↦ by
        by_cases ht : t ∈ deltaStrat σ x₀ k
        · have ht1 := hg_rel ⟨t, deltaStrat_subset_succ σ x₀ k ht⟩ ⟨u₁, hu₁⟩
          have ht2 := hg_rel ⟨t, deltaStrat_subset_succ σ x₀ k ht⟩ ⟨u₂, hu₂⟩
          dsimp only at ht1 ht2
          have hl1 : t ∈ (Xv₁ : Set VStar) ↔ sigmaMem σ t u₁ :=
            ⟨fun h ↦ ⟨Xv₁, hXv₁, h⟩, fun ⟨X, hX, h⟩ ↦ Option.some.inj (hXv₁.symm.trans hX) ▸ h⟩
          have hl2 : t ∈ (Xv₂ : Set VStar) ↔ sigmaMem σ t u₂ :=
            ⟨fun h ↦ ⟨Xv₂, hXv₂, h⟩, fun ⟨X, hX, h⟩ ↦ Option.some.inj (hXv₂.symm.trans hX) ▸ h⟩
          have hr1 : sigmaMem σ (gFun ⟨t, deltaStrat_subset_succ σ x₀ k ht⟩).1
              (gFun ⟨u₁, hu₁⟩).1 ↔
              (gFun ⟨t, deltaStrat_subset_succ σ x₀ k ht⟩).1 ∈ (Xw₁ : Set VStar) :=
            ⟨fun ⟨X, hX, h⟩ ↦ Option.some.inj (hXw₁.symm.trans hX) ▸ h,
             fun h ↦ ⟨Xw₁, hXw₁, h⟩⟩
          have hr2 : sigmaMem σ (gFun ⟨t, deltaStrat_subset_succ σ x₀ k ht⟩).1
              (gFun ⟨u₂, hu₂⟩).1 ↔
              (gFun ⟨t, deltaStrat_subset_succ σ x₀ k ht⟩).1 ∈ (Xw₂ : Set VStar) :=
            ⟨fun ⟨X, hX, h⟩ ↦ Option.some.inj (hXw₂.symm.trans hX) ▸ h,
             fun h ↦ ⟨Xw₂, hXw₂, h⟩⟩
          rw [hl1, hl2, ht1, ht2, hr1, hr2, hXw_eq]
        · have ht_1 : t ∈ (Xv₁ : Set VStar) ↔ t ∈ (Xx₀ : Set VStar) := by
            rcases hu₁ with h1' | ⟨A₁, hA₁, Xv₁', Xz₁', hu₁', hz₁', heqv₁⟩
            · exact absurd h1' h1
            · have h1eq : Xv₁ = Xv₁' := Option.some.inj (hXv₁.symm.trans hu₁')
              have hz1eq : Xz₁' = Xx₀ := Option.some.inj (hz₁'.symm.trans hx₀X)
              have htA : t ∉ A₁ := fun h ↦ ht (hA₁ h)
              rw [h1eq, heqv₁, hz1eq]; simp [htA]
          have ht_2 : t ∈ (Xv₂ : Set VStar) ↔ t ∈ (Xx₀ : Set VStar) := by
            rcases hu₂ with h2' | ⟨A₂, hA₂, Xv₂', Xz₂', hu₂', hz₂', heqv₂⟩
            · exact absurd h2' h2
            · have h2eq : Xv₂ = Xv₂' := Option.some.inj (hXv₂.symm.trans hu₂')
              have hz2eq : Xz₂' = Xx₀ := Option.some.inj (hz₂'.symm.trans hx₀X)
              have htA : t ∉ A₂ := fun h ↦ ht (hA₂ h)
              rw [h2eq, heqv₂, hz2eq]; simp [htA]
          rw [ht_1, ht_2]
      exact Subtype.ext (σ.injOn_dom hXv₁ (SetLike.coe_injective hX_eq ▸ hXv₂))
  have hg_surj : Function.Surjective gFun := by
    intro ⟨w, hw⟩
    by_cases hw_k : w ∈ deltaStrat σ y₀ k
    · refine ⟨⟨(f.symm ⟨w, hw_k⟩).1,
        deltaStrat_subset_succ σ x₀ k (f.symm ⟨w, hw_k⟩).2⟩, Subtype.ext ?_⟩
      rw [hg_old _ (f.symm ⟨w, hw_k⟩).2]
      exact congrArg Subtype.val (f.apply_symm_apply ⟨w, hw_k⟩)
    · obtain ⟨Xw, hXw⟩ := ForcingCond.mem_dom_iff.mp (hΔy_sub_dom hw)
      have hBfin : ((Xy₀ : Set VStar) \ (Xw : Set VStar)).Finite := sdiff_finite_xFamily Xy₀ Xw
      let Bfin : Finset VStar :=
        ((deltaStrat_finite σ y₀ k).toFinset.filter (fun b ↦ b ∈ hBfin.toFinset))
      let Afin : Finset VStar := Bfin.attach.image fun b ↦
        (f.symm ⟨b.1, (deltaStrat_finite σ y₀ k).mem_toFinset.mp (Finset.mem_filter.mp b.2).1⟩).1
      have hAfin_sub : (Afin : Set VStar) ⊆ deltaStrat σ x₀ k := by
        intro a ha
        simp only [Afin, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        exact (f.symm ⟨b, (deltaStrat_finite σ y₀ k).mem_toFinset.mp
          (Finset.mem_filter.mp hb).1⟩).2
      obtain ⟨v, hv, Xv, hXv, heqv⟩ := deltaStrat_claim3 hx₀ hx₀X
        (mem_deltaStrat_self σ x₀ k) hx₀X Afin ∅ hAfin_sub (by simp)
      have heqv' : (Xv : Set VStar) = (Xx₀ : Set VStar) \ (Afin : Set VStar) := by
        simpa using heqv
      have hnv : v ∉ deltaStrat σ x₀ k := by
        intro hv_k
        have hfv := (f ⟨v, hv_k⟩).2
        obtain ⟨Xfv, hXfv⟩ := ForcingCond.mem_dom_iff.mp
          (hΔy_sub_dom (deltaStrat_subset_succ σ y₀ k hfv))
        have hX_eq : (Xfv : Set VStar) = (Xw : Set VStar) := Set.ext fun b ↦ by
          by_cases hb : b ∈ deltaStrat σ y₀ k
          · let a := (f.symm ⟨b, hb⟩).1
            have ha : a ∈ deltaStrat σ x₀ k := (f.symm ⟨b, hb⟩).2
            have hfa : (f ⟨a, ha⟩).1 = b := congrArg Subtype.val (f.apply_symm_apply ⟨b, hb⟩)
            have hrel_y₀ := stage.map_rel ⟨a, ha⟩ ⟨x₀, mem_deltaStrat_self σ x₀ k⟩
            have hrel_v := stage.map_rel ⟨a, ha⟩ ⟨v, hv_k⟩
            change sigmaMem σ a x₀ ↔ sigmaMem σ (f ⟨a, ha⟩).1
              (f ⟨x₀, mem_deltaStrat_self σ x₀ k⟩).1 at hrel_y₀
            change sigmaMem σ a v ↔ sigmaMem σ (f ⟨a, ha⟩).1 (f ⟨v, hv_k⟩).1 at hrel_v
            rw [hfa, hf_base] at hrel_y₀
            rw [hfa] at hrel_v
            have hb_Xfv : b ∈ (Xfv : Set VStar) ↔ a ∈ (Xv : Set VStar) := by
              constructor
              · intro h
                obtain ⟨X, hX, haX⟩ := hrel_v.mpr ⟨Xfv, hXfv, h⟩
                exact Option.some.inj (hXv.symm.trans hX) ▸ haX
              · intro h
                obtain ⟨X, hX, hbX⟩ := hrel_v.mp ⟨Xv, hXv, h⟩
                exact Option.some.inj (hXfv.symm.trans hX) ▸ hbX
            have ha_Xx₀ : a ∈ (Xx₀ : Set VStar) ↔ b ∈ (Xy₀ : Set VStar) := by
              constructor
              · intro h
                obtain ⟨X, hX, hbX⟩ := hrel_y₀.mp ⟨Xx₀, hx₀X, h⟩
                exact Option.some.inj (hy₀X.symm.trans hX) ▸ hbX
              · intro h
                obtain ⟨X, hX, haX⟩ := hrel_y₀.mpr ⟨Xy₀, hy₀X, h⟩
                exact Option.some.inj (hx₀X.symm.trans hX) ▸ haX
            have ha_Afin : a ∈ Afin ↔ b ∈ (Xy₀ : Set VStar) \ (Xw : Set VStar) := by
              simp only [Afin, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
                Bfin, Finset.mem_filter, Set.Finite.mem_toFinset]
              constructor
              · rintro ⟨b', ⟨hb', hb'diff⟩, heqb⟩
                have hbeq : (⟨b', hb'⟩ : {y // y ∈ deltaStrat σ y₀ k}) = ⟨b, hb⟩ :=
                  f.symm.injective (Subtype.ext heqb)
                cases hbeq
                exact hb'diff
              · intro hbdiff
                exact ⟨b, ⟨hb, hbdiff⟩, rfl⟩
            rw [hb_Xfv, heqv', Set.mem_sdiff, Finset.mem_coe, ha_Xx₀, ha_Afin]
            have hXw_sub := (deltaStrat_claim1 hy₀ hy₀X (k + 1)).2 hw hXw
            constructor
            · rintro ⟨hbXy₀, hnot⟩
              by_contra hnbXw
              exact hnot ⟨hbXy₀, hnbXw⟩
            · intro hbXw
              exact ⟨hXw_sub hbXw, fun ⟨_, h⟩ ↦ h hbXw⟩
          · have hXfv_sub := (deltaStrat_claim1 hy₀ hy₀X k).2 hfv hXfv
            have hXfv_diff := deltaStrat_claim2 hy₀ hy₀X k (mem_deltaStrat_self σ y₀ k) hfv
              hy₀X hXfv
            have hb_Xfv : b ∈ (Xfv : Set VStar) ↔ b ∈ (Xy₀ : Set VStar) :=
              ⟨fun h ↦ hXfv_sub h, fun h ↦ by by_contra hnb; exact hb (hXfv_diff ⟨h, hnb⟩)⟩
            rcases hw with hw_k' | ⟨Bw, hBw, Xw', Xzw, hw', hzw, heqw⟩
            · exact absurd hw_k' hw_k
            · have hXw_eq : Xw = Xw' := Option.some.inj (hXw.symm.trans hw')
              have hXz_eq : Xzw = Xy₀ := Option.some.inj (hzw.symm.trans hy₀X)
              have hbB : b ∉ Bw := fun h ↦ hb (hBw h)
              have hb_Xw : b ∈ (Xw : Set VStar) ↔ b ∈ (Xy₀ : Set VStar) := by
                rw [hXw_eq, heqw, hXz_eq]; simp [hbB]
              rw [hb_Xfv, hb_Xw]
        exact hw_k (σ.injOn_dom hXfv (SetLike.coe_injective hX_eq ▸ hXw) ▸ hfv)
      have hgv := hg_new v hv hnv
      obtain ⟨Xgv, hXgv, heq_gv⟩ := hgv.2.2
      have hspec := imageA_spec hv hnv hXv
      have himg : (imageA hv : Set VStar) = (Xy₀ : Set VStar) \ (Xw : Set VStar) := by
        ext b
        rcases hw with hw_k' | ⟨Bw, hBw, Xw', Xzw, hw', hzw, heqw⟩
        · exact absurd hw_k' hw_k
        · have hXw_eq : Xw = Xw' := Option.some.inj (hXw.symm.trans hw')
          have hXz_eq : Xzw = Xy₀ := Option.some.inj (hzw.symm.trans hy₀X)
          by_cases hb : b ∈ deltaStrat σ y₀ k
          · let a := (f.symm ⟨b, hb⟩).1
            have ha : a ∈ deltaStrat σ x₀ k := (f.symm ⟨b, hb⟩).2
            have hfa : (f ⟨a, ha⟩).1 = b := congrArg Subtype.val (f.apply_symm_apply ⟨b, hb⟩)
            have hb_mem :
                b ∈ (imageA hv : Set VStar) ↔ a ∈ (Xx₀ : Set VStar) \ (Xv : Set VStar) := by
              have h1 := hspec.2 ⟨a, ha⟩
              rw [hfa] at h1
              exact h1
            have ha_Afin : a ∈ (Xx₀ : Set VStar) \ (Xv : Set VStar) ↔ a ∈ Afin := by
              rw [heqv']
              have haXx₀ : a ∈ (Xx₀ : Set VStar) := (deltaStrat_claim1 hx₀ hx₀X k).1 ha
              simp [haXx₀]
            have ha_Afin2 : a ∈ Afin ↔ b ∈ (Xy₀ : Set VStar) \ (Xw : Set VStar) := by
              simp only [Afin, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
                Bfin, Finset.mem_filter, Set.Finite.mem_toFinset]
              constructor
              · rintro ⟨b', ⟨hb', hb'diff⟩, heqb⟩
                have hbeq : (⟨b', hb'⟩ : {y // y ∈ deltaStrat σ y₀ k}) = ⟨b, hb⟩ :=
                  f.symm.injective (Subtype.ext heqb)
                cases hbeq
                exact hb'diff
              · intro hbdiff
                exact ⟨b, ⟨hb, hbdiff⟩, rfl⟩
            exact hb_mem.trans (ha_Afin.trans ha_Afin2)
          · constructor
            · intro hbimg
              exact absurd (hspec.1 hbimg) hb
            · rintro ⟨hbXy₀, hnbXw⟩
              rw [hXw_eq, heqw, hXz_eq] at hnbXw
              simp only [Set.mem_sdiff, not_and, not_not] at hnbXw
              exact absurd (hBw (hnbXw hbXy₀)) hb
      have hX_eq : Xgv = Xw := SetLike.coe_injective <| by
        rw [heq_gv, himg]
        ext b
        have hXw_sub := (deltaStrat_claim1 hy₀ hy₀X (k + 1)).2 hw hXw
        by_cases hb : b ∈ (Xw : Set VStar)
        · simp [hXw_sub hb, hb]
        · simp [hb]
      exact ⟨⟨v, hv⟩, Subtype.ext (σ.injOn_dom hXgv (hX_eq ▸ hXw))⟩
  let next : IsoStage σ x₀ y₀ (k + 1) :=
    { toEquiv := Equiv.ofBijective gFun ⟨hg_inj, hg_surj⟩
      map_base := fun hx ↦ by
        change (gFun ⟨x₀, hx⟩).1 = y₀
        rw [hg_old x₀ (mem_deltaStrat_self σ x₀ k)]
        exact hf_base
      map_rel := fun u v ↦ hg_rel u v }
  exact ⟨next, fun u hu ↦ hg_old u hu⟩

private noncomputable def isoStageSeq {σ : ForcingCond} {x₀ y₀ : VStar}
    (hx₀ : Good1 σ [x₀]) (hy₀ : Good1 σ [y₀]) : (k : ℕ) → IsoStage σ x₀ y₀ k
  | 0 =>
    { toEquiv :=
        { toFun := fun _ ↦ ⟨y₀, by simp⟩
          invFun := fun _ ↦ ⟨x₀, by simp⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext
            (by simp only [deltaStrat_zero, Set.mem_singleton_iff] at hx; exact hx.symm)
          right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext
            (by simp only [deltaStrat_zero, Set.mem_singleton_iff] at hy; exact hy.symm) }
      map_base := fun _ ↦ rfl
      map_rel := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
        simp only [deltaStrat_zero, Set.mem_singleton_iff] at hu hv
        obtain rfl := hu
        obtain rfl := hv
        obtain ⟨Xx₀, hx₀X⟩ := ForcingCond.mem_dom_iff.mp
          (hx₀.1 (mem_deltaList_of_mem (List.mem_singleton.mpr rfl)))
        obtain ⟨Xy₀, hy₀X⟩ := ForcingCond.mem_dom_iff.mp
          (hy₀.1 (mem_deltaList_of_mem (List.mem_singleton.mpr rfl)))
        exact iff_of_true ⟨Xx₀, hx₀X, σ.self_mem hx₀X⟩ ⟨Xy₀, hy₀X, σ.self_mem hy₀X⟩ }
  | k + 1 => Classical.choose (exists_nextIsoStage hx₀ hy₀ k (isoStageSeq hx₀ hy₀ k))

/-- Any two elements `x₀, y₀` whose singleton sequences are `Good1 σ` form a `Good2 σ` pair
`[(x₀, y₀)]` (`Lemma SecondLemmaGood`). -/
theorem secondLemmaGood (σ : ForcingCond) {x₀ y₀ : VStar}
    (hx₀ : Good1 σ [x₀]) (hy₀ : Good1 σ [y₀]) : Good2 σ [(x₀, y₀)] := by
  classical
  have hx_eq : DeltaList σ [x₀] = ⋃ k : ℕ, deltaStrat σ x₀ k :=
    deltaList_singleton_eq_iUnion_deltaStrat hx₀
  have hy_eq : DeltaList σ [y₀] = ⋃ k : ℕ, deltaStrat σ y₀ k :=
    deltaList_singleton_eq_iUnion_deltaStrat hy₀
  let seq := isoStageSeq hx₀ hy₀
  have seq_succ : ∀ k u hu,
      ((seq (k + 1)).toEquiv ⟨u, deltaStrat_subset_succ σ x₀ k hu⟩).1 =
        ((seq k).toEquiv ⟨u, hu⟩).1 :=
    fun k ↦ Classical.choose_spec (exists_nextIsoStage hx₀ hy₀ k (isoStageSeq hx₀ hy₀ k))
  have seq_mono : ∀ {m n : ℕ} (hmn : m ≤ n) u (hm : u ∈ deltaStrat σ x₀ m),
      ((seq n).toEquiv ⟨u, deltaStrat_mono hmn hm⟩).1 = ((seq m).toEquiv ⟨u, hm⟩).1 := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | step hle ih =>
      intro u hm
      rw [seq_succ _ u (deltaStrat_mono hle hm)]
      exact ih u hm
  have seq_symm_mono : ∀ {m n : ℕ} (hmn : m ≤ n) w (hm : w ∈ deltaStrat σ y₀ m),
      ((seq n).toEquiv.symm ⟨w, deltaStrat_mono hmn hm⟩).1 =
        ((seq m).toEquiv.symm ⟨w, hm⟩).1 := by
    intro m n hmn w hm
    let u := ((seq m).toEquiv.symm ⟨w, hm⟩).1
    have hu : u ∈ deltaStrat σ x₀ m := ((seq m).toEquiv.symm ⟨w, hm⟩).2
    have heq : (seq n).toEquiv ⟨u, deltaStrat_mono hmn hu⟩ = ⟨w, deltaStrat_mono hmn hm⟩ := by
      refine Subtype.ext ?_
      rw [seq_mono hmn u hu]
      exact congrArg Subtype.val ((seq m).toEquiv.apply_symm_apply ⟨w, hm⟩)
    exact congrArg Subtype.val ((seq n).toEquiv.symm_apply_eq.mpr heq.symm)
  let toFun : {x // x ∈ DeltaList σ [x₀]} → {y // y ∈ DeltaList σ [y₀]} := fun x ↦
    let hex : ∃ k : ℕ, x.1 ∈ deltaStrat σ x₀ k :=
      Set.mem_iUnion.mp (Eq.mp (congrArg (fun S : Set VStar ↦ x.1 ∈ S) hx_eq) x.2)
    let k := Nat.find hex
    ⟨((seq k).toEquiv ⟨x.1, Nat.find_spec hex⟩).1,
      Eq.mp (congrArg (fun S : Set VStar ↦ ((seq k).toEquiv ⟨x.1, Nat.find_spec hex⟩).1 ∈ S)
        hy_eq.symm)
        (Set.mem_iUnion.mpr ⟨k, ((seq k).toEquiv ⟨x.1, Nat.find_spec hex⟩).2⟩)⟩
  let invFun : {y // y ∈ DeltaList σ [y₀]} → {x // x ∈ DeltaList σ [x₀]} := fun y ↦
    let hex : ∃ k : ℕ, y.1 ∈ deltaStrat σ y₀ k :=
      Set.mem_iUnion.mp (Eq.mp (congrArg (fun S : Set VStar ↦ y.1 ∈ S) hy_eq) y.2)
    let k := Nat.find hex
    ⟨((seq k).toEquiv.symm ⟨y.1, Nat.find_spec hex⟩).1,
      Eq.mp (congrArg (fun S : Set VStar ↦ ((seq k).toEquiv.symm ⟨y.1, Nat.find_spec hex⟩).1 ∈ S)
        hx_eq.symm)
        (Set.mem_iUnion.mpr ⟨k, ((seq k).toEquiv.symm ⟨y.1, Nat.find_spec hex⟩).2⟩)⟩
  have toFun_eq_of_mem : ∀ (x : {x // x ∈ DeltaList σ [x₀]}) (k : ℕ)
      (hxk : x.1 ∈ deltaStrat σ x₀ k),
      (toFun x).1 = ((seq k).toEquiv ⟨x.1, hxk⟩).1 := by
    intro x k hxk
    dsimp only [toFun]
    generalize_proofs hex
    have hle : Nat.find hex ≤ k := Nat.find_min' hex hxk
    exact (seq_mono hle x.1 (Nat.find_spec hex)).symm
  have invFun_eq_of_mem : ∀ (y : {y // y ∈ DeltaList σ [y₀]}) (k : ℕ)
      (hyk : y.1 ∈ deltaStrat σ y₀ k),
      (invFun y).1 = ((seq k).toEquiv.symm ⟨y.1, hyk⟩).1 := by
    intro y k hyk
    dsimp only [invFun]
    generalize_proofs hex
    have hle : Nat.find hex ≤ k := Nat.find_min' hex hyk
    exact (seq_symm_mono hle y.1 (Nat.find_spec hex)).symm
  let fIso : Subrel (sigmaMem σ) (· ∈ DeltaList σ [x₀]) ≃r
      Subrel (sigmaMem σ) (· ∈ DeltaList σ [y₀]) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp
          (Eq.mp (congrArg (fun S : Set VStar ↦ x.1 ∈ S) hx_eq) x.2)
        have h1 : (toFun x).1 = ((seq k).toEquiv ⟨x.1, hxk⟩).1 := toFun_eq_of_mem x k hxk
        have hyk : (toFun x).1 ∈ deltaStrat σ y₀ k := h1 ▸ ((seq k).toEquiv ⟨x.1, hxk⟩).2
        rw [invFun_eq_of_mem (toFun x) k hyk]
        have hsub : (⟨(toFun x).1, hyk⟩ : {y // y ∈ deltaStrat σ y₀ k}) =
            (seq k).toEquiv ⟨x.1, hxk⟩ := Subtype.ext h1
        rw [hsub]
        simp
      right_inv := fun y ↦ Subtype.ext <| by
        obtain ⟨k, hyk⟩ := Set.mem_iUnion.mp
          (Eq.mp (congrArg (fun S : Set VStar ↦ y.1 ∈ S) hy_eq) y.2)
        have h1 : (invFun y).1 = ((seq k).toEquiv.symm ⟨y.1, hyk⟩).1 := invFun_eq_of_mem y k hyk
        have hxk : (invFun y).1 ∈ deltaStrat σ x₀ k :=
          h1 ▸ ((seq k).toEquiv.symm ⟨y.1, hyk⟩).2
        rw [toFun_eq_of_mem (invFun y) k hxk]
        have hsub : (⟨(invFun y).1, hxk⟩ : {x // x ∈ deltaStrat σ x₀ k}) =
            (seq k).toEquiv.symm ⟨y.1, hyk⟩ := Subtype.ext h1
        rw [hsub]
        simp
      map_rel_iff' := fun {u v} ↦ by
        obtain ⟨m, hum⟩ := Set.mem_iUnion.mp
          (Eq.mp (congrArg (fun S : Set VStar ↦ u.1 ∈ S) hx_eq) u.2)
        obtain ⟨n, hvn⟩ := Set.mem_iUnion.mp
          (Eq.mp (congrArg (fun S : Set VStar ↦ v.1 ∈ S) hx_eq) v.2)
        let k := max m n
        have huk := deltaStrat_mono (le_max_left m n) hum
        have hvk := deltaStrat_mono (le_max_right m n) hvn
        have hfu := toFun_eq_of_mem u k huk
        have hfv := toFun_eq_of_mem v k hvk
        change sigmaMem σ (toFun u).1 (toFun v).1 ↔ sigmaMem σ u.1 v.1
        rw [hfu, hfv]
        exact ((seq k).map_rel ⟨u.1, huk⟩ ⟨v.1, hvk⟩).symm }
  refine ⟨by simpa using hx₀, by simpa using hy₀, ?_, fun p hp hp1 ↦ ?_⟩
  · exact ((subrelCongr (by simp : DeltaList σ ([(x₀, y₀)].map Prod.fst) = DeltaList σ [x₀])).trans
      fIso).trans
      (subrelCongr (by simp : DeltaList σ [y₀] = DeltaList σ ([(x₀, y₀)].map Prod.snd)))
  · simp only [List.mem_singleton] at hp
    subst hp
    exact (toFun_eq_of_mem ⟨x₀, by simpa using hp1⟩ 0 (by simp)).trans
      ((seq 0).map_base (by simp))

end SecondLemmaGood

end Papers.arxiv_2509_14222
