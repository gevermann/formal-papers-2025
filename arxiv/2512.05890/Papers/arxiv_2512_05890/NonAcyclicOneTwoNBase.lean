module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/


public import Papers.arxiv_2512_05890.AcyclicOneJ
public import Papers.arxiv_2512_05890.Structure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Base Infrastructure for Non-Acyclic Enumeration `{1, 2, n}` (Theorem 5.2)

Definitions, reversal symmetry, component-peeling lemmas, and tail-contraction lemmas supporting
Section 5, Theorem 5.2 (`\label{thm:12n}`, `lines 1274–1317`) of Kassie Archer, Aaron Geary, and
Robert P. Laudone, *Seaweed algebras with restricted part sizes* (`arXiv:2512.05890v3`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_05890.meanderOneTwoNCount`,
  `Papers.arxiv_2512_05890.meanderOneTwoNGF`: indexed count `a_{n,k}^{\{1,2,n\}}` and
  generating function `A_{\{1,2,n\}}(x, y)`.
- `Papers.arxiv_2512_05890.rOneTwoMeanders`, `Papers.arxiv_2512_05890.sOneTwoMeanders`,
  `Papers.arxiv_2512_05890.rOneTwoCount`, `Papers.arxiv_2512_05890.sOneTwoCount`,
  `Papers.arxiv_2512_05890.rOneTwoGF`, `Papers.arxiv_2512_05890.sOneTwoGF`: meanders of shape
  `\frac{n}{\alpha}` with `\alpha \in \mathcal{M}_n^{\{1,2\}}`, their counts, and their
  generating functions.
- `Papers.arxiv_2512_05890.peel_one_one_index`,
  `Papers.arxiv_2512_05890.peel_two_two_index`,
  `Papers.arxiv_2512_05890.peel_two_one_one_index`,
  `Papers.arxiv_2512_05890.peel_two_one_two_one_index`,
  `Papers.arxiv_2512_05890.contract_two_two_two_one_index`,
  `Papers.arxiv_2512_05890.meanderIndex_single_single`: component-peeling and contraction
  invariants for `r_{n,k}` and `s_{n,k}`.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Counts and generating functions `A_{\{1,2,n\}}`, `R`, `S` -/

/-- Number `a_{n,k}^{\{1,2,n\}}` of meanders of length `n` and index `k` with parts in
`{1, 2, n}`. -/
noncomputable def meanderOneTwoNCount (n k : ℕ) : ℕ :=
  meanderCount {1, 2, n} n k

theorem meanderOneTwoNCount_def (n k : ℕ) :
    meanderOneTwoNCount n k = meanderCount {1, 2, n} n k := by
  rfl

/-- Bivariate generating function `A_{\{1,2,n\}}(x, y) = \sum_{n,k \ge 0} a_{n,k}^{\{1,2,n\}}
x^n y^k`. -/
noncomputable def meanderOneTwoNGF : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (meanderOneTwoNCount (d 0) (d 1) : ℚ)

theorem meanderOneTwoNGF_def :
    meanderOneTwoNGF = fun d ↦ (meanderOneTwoNCount (d 0) (d 1) : ℚ) := by
  rfl

@[simp]
theorem coeff_meanderOneTwoNGF (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d meanderOneTwoNGF = (meanderOneTwoNCount (d 0) (d 1) : ℚ) := by
  rfl

/-- Meanders of length `n` with upper composition `n` (for `n ≥ 1`, and `Finset.univ` at `n = 0`)
and lower composition having parts in `{1, 2}`. -/
noncomputable def rOneTwoMeanders (n : ℕ) : Finset (Meander n) := by
  classical
  exact Finset.univ.filter fun M : Meander n ↦
    (∀ hn : 0 < n, M.upper = Composition.single n hn) ∧ HasPartsIn {1, 2} M.lower

@[simp]
theorem mem_rOneTwoMeanders_iff {n : ℕ} {M : Meander n} :
    M ∈ rOneTwoMeanders n ↔
      (∀ hn : 0 < n, M.upper = Composition.single n hn) ∧ HasPartsIn {1, 2} M.lower := by
  classical
  simp [rOneTwoMeanders]

/-- Subclass of `rOneTwoMeanders n` whose lower composition begins with `2` and ends with `1`. -/
noncomputable def sOneTwoMeanders (n : ℕ) : Finset (Meander n) := by
  classical
  exact (rOneTwoMeanders n).filter fun M ↦
    [2] <+: M.lower.blocks ∧ M.lower.blocks.getLast? = some 1

@[simp]
theorem mem_sOneTwoMeanders_iff {n : ℕ} {M : Meander n} :
    M ∈ sOneTwoMeanders n ↔
      M ∈ rOneTwoMeanders n ∧ [2] <+: M.lower.blocks ∧ M.lower.blocks.getLast? = some 1 := by
  classical
  simp [sOneTwoMeanders]

/-- Count `r_{n,k}` of meanders in `rOneTwoMeanders n` with index `k`. -/
noncomputable def rOneTwoCount (n k : ℕ) : ℕ := by
  classical
  exact ((rOneTwoMeanders n).filter fun M ↦ M.meanderIndex = k).card

theorem rOneTwoCount_def (n k : ℕ)
    [DecidablePred fun M : Meander n ↦ M.meanderIndex = k] :
    rOneTwoCount n k = ((rOneTwoMeanders n).filter fun M ↦ M.meanderIndex = k).card := by
  classical
  unfold rOneTwoCount
  convert rfl

/-- Count `s_{n,k}` of meanders in `sOneTwoMeanders n` with index `k`. -/
noncomputable def sOneTwoCount (n k : ℕ) : ℕ := by
  classical
  exact ((sOneTwoMeanders n).filter fun M ↦ M.meanderIndex = k).card

theorem sOneTwoCount_def (n k : ℕ)
    [DecidablePred fun M : Meander n ↦ M.meanderIndex = k] :
    sOneTwoCount n k = ((sOneTwoMeanders n).filter fun M ↦ M.meanderIndex = k).card := by
  classical
  unfold sOneTwoCount
  convert rfl

/-- Generating function `R(x, y) = \sum_{n,k \ge 0} r_{n,k} x^n y^k`. -/
noncomputable def rOneTwoGF : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (rOneTwoCount (d 0) (d 1) : ℚ)

theorem rOneTwoGF_def : rOneTwoGF = fun d ↦ (rOneTwoCount (d 0) (d 1) : ℚ) := by
  rfl

@[simp]
theorem coeff_rOneTwoGF (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d rOneTwoGF = (rOneTwoCount (d 0) (d 1) : ℚ) := by
  rfl

/-- Generating function `S(x, y) = \sum_{n,k \ge 0} s_{n,k} x^n y^k`. -/
noncomputable def sOneTwoGF : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (sOneTwoCount (d 0) (d 1) : ℚ)

theorem sOneTwoGF_def : sOneTwoGF = fun d ↦ (sOneTwoCount (d 0) (d 1) : ℚ) := by
  rfl

@[simp]
theorem coeff_sOneTwoGF (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d sOneTwoGF = (sOneTwoCount (d 0) (d 1) : ℚ) := by
  rfl

@[simp]
theorem rOneTwoCount_zero_left (k : ℕ) :
    rOneTwoCount 0 k = if k = 0 then 1 else 0 := by
  classical
  rw [rOneTwoCount_def]
  have huniv : rOneTwoMeanders 0 = Finset.univ := by ext M; simp
  rw [huniv]
  split_ifs with hk
  · subst hk
    have hfilt : (Finset.univ.filter fun M : Meander 0 ↦ M.meanderIndex = 0) = Finset.univ := by
      ext M; simp
    rw [hfilt, Finset.card_univ, card_meander_zero]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro M _; simp [Ne.symm hk]

@[simp]
theorem rOneTwoCount_zero_right {n : ℕ} (hn : 1 ≤ n) : rOneTwoCount n 0 = 0 := by
  classical
  rw [rOneTwoCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M _ hidx
  have := M.one_le_meanderIndex hn
  omega

theorem rOneTwoCount_eq_zero_of_lt {n k : ℕ} (hnk : n < k) : rOneTwoCount n k = 0 := by
  classical
  rw [rOneTwoCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M _ hidx
  have := M.meanderIndex_le
  omega

@[simp]
theorem sOneTwoCount_zero_right (n : ℕ) : sOneTwoCount n 0 = 0 := by
  classical
  rw [sOneTwoCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M hM hidx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mem_sOneTwoMeanders_iff] at hM
    rw [(Composition.blocks_eq_nil M.lower).mpr rfl] at hM
    simp at hM
  · have := M.one_le_meanderIndex hn; omega

theorem sOneTwoCount_eq_zero_of_lt_three {n k : ℕ} (hn : n < 3) : sOneTwoCount n k = 0 := by
  classical
  rw [sOneTwoCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M hM _
  rw [mem_sOneTwoMeanders_iff] at hM
  rcases hM.2.1 with ⟨t, ht⟩
  rcases t with _ | ⟨x, xs⟩
  · have hlast := hM.2.2; rw [← ht] at hlast; simp at hlast
  · have hx : 0 < x := M.lower.blocks_pos (by rw [← ht]; simp)
    have hMsum := M.lower.blocks_sum
    rw [← ht] at hMsum
    simp only [List.singleton_append, List.sum_cons] at hMsum
    omega

theorem sOneTwoCount_eq_zero_of_lt {n k : ℕ} (hnk : n < k) : sOneTwoCount n k = 0 := by
  classical
  rw [sOneTwoCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M _ hidx
  have := M.meanderIndex_le; omega

/-! ### Graph isomorphism, component peeling, and tail contraction lemmas -/

private lemma meanderIndex_eq_of_componentEquiv {m n : ℕ} (M : Meander n) (M' : Meander m)
    (eComp : M'.meanderGraph.ConnectedComponent ≃ M.meanderGraph.ConnectedComponent)
    (hcyc_iff : ∀ C : M'.meanderGraph.ConnectedComponent,
      M.IsCycleComponent (eComp C) ↔ M'.IsCycleComponent C) :
    M.meanderIndex = M'.meanderIndex := by
  classical
  have hcard : Fintype.card M.meanderGraph.ConnectedComponent =
      Fintype.card M'.meanderGraph.ConnectedComponent := (Fintype.card_congr eComp).symm
  have hcyc : M.cycleCount = M'.cycleCount := by
    rw [M.cycleCount_def, M'.cycleCount_def]
    refine Finset.card_bij (fun D _ ↦ eComp.symm D)
      (fun D hD ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
        exact (hcyc_iff _).mp (by simpa using hD))
      (fun _ _ _ _ h ↦ eComp.symm.injective h)
      (fun C hC ↦ ⟨eComp C, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
        exact (hcyc_iff C).mpr hC, by simp⟩)
  rw [M.meanderIndex_eq_card_components_add_cycleCount,
    M'.meanderIndex_eq_card_components_add_cycleCount, hcard, hcyc]

private lemma reachable_of_adj_mono {m n : ℕ} (M : Meander n) (M' : Meander m) (ι : Fin m → Fin n)
    (hadj : ∀ {u v : Fin m}, M'.meanderGraph.Adj u v → M.meanderGraph.Adj (ι u) (ι v))
    {u v : Fin m} (huv : M'.meanderGraph.Reachable u v) :
    M.meanderGraph.Reachable (ι u) (ι v) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at huv ⊢
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | @tail _ _ _ hbc ih => exact ih.tail (hadj hbc)

private lemma reachable_embed_bwd {m n : ℕ} (M : Meander n) (M' : Meander m) (ι : Fin m → Fin n)
    (hup : ∀ u : Fin m, M.upperArc (ι u) = ι (M'.upperArc u))
    (hlo : ∀ u : Fin m, M.lowerArc (ι u) = ι (M'.lowerArc u))
    {u : Fin m} {y : Fin n} (huy : M.meanderGraph.Reachable (ι u) y) :
    ∃ v : Fin m, y = ι v ∧ M'.meanderGraph.Reachable u v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at huy
  induction huy with
  | refl => exact ⟨u, rfl, by rfl⟩
  | @tail _ _ _ hbc ih =>
    rcases ih with ⟨v, rfl, huv⟩; rw [Meander.meanderGraph_adj] at hbc
    rcases hbc with ⟨_, hu | hl⟩
    · exact ⟨M'.upperArc v, hu.symm.trans (hup v), huv.trans (M'.reachable_upperArc v)⟩
    · exact ⟨M'.lowerArc v, hl.symm.trans (hlo v), huv.trans (M'.reachable_lowerArc v)⟩

private lemma meanderIndex_of_iso {n : ℕ} (M M' : Meander n) (e : Fin n ≃ Fin n)
    (hup : ∀ u : Fin n, M.upperArc (e u) = e (M'.upperArc u))
    (hlo : ∀ u : Fin n, M.lowerArc (e u) = e (M'.lowerArc u)) :
    M.meanderIndex = M'.meanderIndex := by
  let eIso : M'.meanderGraph ≃g M.meanderGraph :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        simp only [Meander.meanderGraph_adj, ne_eq, e.apply_eq_iff_eq, hup, hlo] }
  refine meanderIndex_eq_of_componentEquiv M M' eIso.connectedComponentEquiv
    (SimpleGraph.ConnectedComponent.ind fun u ↦ ?_)
  simp only [SimpleGraph.Iso.connectedComponentEquiv_apply, SimpleGraph.ConnectedComponent.map_mk,
    Meander.isCycleComponent_def, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq]
  refine ⟨fun h v hv ↦ ?_, fun h x hx ↦ ?_⟩
  · have hxu := h (e v) ((SimpleGraph.Iso.reachable_iff (φ := eIso)).mpr hv.symm).symm
    rw [hup, hlo, ne_eq, ne_eq, e.apply_eq_iff_eq, e.apply_eq_iff_eq] at hxu; exact hxu
  · have hx' : x = e (e.symm x) := (e.apply_symm_apply x).symm
    have hu := h (e.symm x)
      ((SimpleGraph.Iso.reachable_iff (φ := eIso)).mp (by simpa [eIso] using hx))
    rw [hx', hup, hlo, ne_eq, ne_eq, e.apply_eq_iff_eq, e.apply_eq_iff_eq]; exact hu

private lemma meanderIndex_peel_aux {m n : ℕ} (M : Meander n) (M' : Meander m)
    (ι : Fin m ↪ Fin n) (r₀ : Fin n)
    (hup : ∀ u : Fin m, M.upperArc (ι u) = ι (M'.upperArc u))
    (hlo : ∀ u : Fin m, M.lowerArc (ι u) = ι (M'.lowerArc u))
    (hr₀_not : r₀ ∉ Set.range ι)
    (hr₀ : ∀ x : Fin n, x ∉ Set.range ι → M.meanderGraph.Reachable r₀ x) :
    Fintype.card M.meanderGraph.ConnectedComponent =
      Fintype.card M'.meanderGraph.ConnectedComponent + 1 ∧
    ∀ cyc0 : Bool,
      (M.IsCycleComponent (M.meanderGraph.connectedComponentMk r₀) ↔ cyc0 = true) →
      M.cycleCount = M'.cycleCount + (if cyc0 then 1 else 0) := by
  classical
  have hadj_fwd : ∀ {u v : Fin m}, M'.meanderGraph.Adj u v → M.meanderGraph.Adj (ι u) (ι v) := by
    intro u v hadj; rw [Meander.meanderGraph_adj] at hadj ⊢
    rcases hadj with ⟨hne, hu | hl⟩
    · exact ⟨fun h ↦ hne (ι.injective h), Or.inl (by rw [hup, hu])⟩
    · exact ⟨fun h ↦ hne (ι.injective h), Or.inr (by rw [hlo, hl])⟩
  have hreach_fwd {u v : Fin m} :=
    @reachable_of_adj_mono m n M M' ι hadj_fwd u v
  have hreach_bwd := @reachable_embed_bwd m n M M' ι hup hlo
  let inv : Fin n → Option M'.meanderGraph.ConnectedComponent := fun x ↦
    if hx : ∃ u : Fin m, ι u = x then
      some (M'.meanderGraph.connectedComponentMk (Classical.choose hx))
    else none
  have hinv_ι : ∀ u : Fin m, inv (ι u) = some (M'.meanderGraph.connectedComponentMk u) := by
    intro u; dsimp [inv]; split_ifs with hex
    · rw [ι.injective (Classical.choose_spec hex)]
    · exact absurd ⟨u, rfl⟩ hex
  have hinv_not : ∀ x : Fin n, x ∉ Set.range ι → inv x = none := fun x hx ↦
    dite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hinv_reach : ∀ {a b : Fin n}, M.meanderGraph.Reachable a b → inv a = inv b := by
    intro a b hab
    by_cases ha : a ∈ Set.range ι
    · rcases ha with ⟨u, rfl⟩
      rcases hreach_bwd hab with ⟨v, rfl, huv⟩
      rw [hinv_ι, hinv_ι, SimpleGraph.ConnectedComponent.sound huv]
    · have hb : b ∉ Set.range ι := fun ⟨v, hv⟩ ↦ by
        rcases hreach_bwd (hv ▸ hab.symm) with ⟨w, hw, _⟩
        exact ha ⟨w, hw.symm⟩
      rw [hinv_not a ha, hinv_not b hb]
  let eComp : Option M'.meanderGraph.ConnectedComponent ≃ M.meanderGraph.ConnectedComponent :=
    { toFun := fun x ↦ x.elim (M.meanderGraph.connectedComponentMk r₀)
        (Quot.lift (fun u ↦ M.meanderGraph.connectedComponentMk (ι u)) fun _ _ h ↦
          Quot.sound (hreach_fwd h))
      invFun := Quot.lift inv fun _ _ h ↦ hinv_reach h
      left_inv := by
        rintro (_ | C)
        · exact hinv_not r₀ hr₀_not
        · induction C using SimpleGraph.ConnectedComponent.ind with | h u => exact hinv_ι u
      right_inv := SimpleGraph.ConnectedComponent.ind fun x ↦ by
        by_cases hx : x ∈ Set.range ι
        · rcases hx with ⟨u, rfl⟩
          change (inv (ι u)).elim (M.meanderGraph.connectedComponentMk r₀) _ = _
          rw [hinv_ι]; rfl
        · change (inv x).elim (M.meanderGraph.connectedComponentMk r₀) _ = _
          rw [hinv_not x hx]; exact Quot.sound (hr₀ x hx) }
  have hcard : Fintype.card M.meanderGraph.ConnectedComponent =
      Fintype.card M'.meanderGraph.ConnectedComponent + 1 := by
    rw [← Fintype.card_congr eComp, Fintype.card_option]
  have hcyc_some : ∀ C : M'.meanderGraph.ConnectedComponent,
      M.IsCycleComponent (eComp (some C)) ↔ M'.IsCycleComponent C :=
    SimpleGraph.ConnectedComponent.ind fun u ↦ by
      change M.IsCycleComponent (M.meanderGraph.connectedComponentMk (ι u)) ↔
        M'.IsCycleComponent (M'.meanderGraph.connectedComponentMk u)
      simp only [Meander.isCycleComponent_def, SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq]
      refine ⟨fun h v hv ↦ ?_, fun h y hy ↦ ?_⟩
      · have hιv := h (ι v) (hreach_fwd hv.symm).symm
        simpa only [hup, hlo, ne_eq, ι.apply_eq_iff_eq] using hιv
      · rcases hreach_bwd hy.symm with ⟨v, rfl, huv⟩
        simpa only [hup, hlo, ne_eq, ι.apply_eq_iff_eq] using h v huv.symm
  refine ⟨hcard, fun cyc0 hcyc0 ↦ ?_⟩
  rw [M.cycleCount_def, M'.cycleCount_def]
  let base := (Finset.univ.filter M'.IsCycleComponent).image (fun C ↦ eComp (some C))
  have hbase_card : base.card = (Finset.univ.filter M'.IsCycleComponent).card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ Option.some.inj (eComp.injective h))
  have hnot_mem : eComp none ∉ base := by
    simp only [base, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro C _ h; have h1 := eComp.injective h; cases h1
  cases cyc0
  · have hnot0 : ¬ M.IsCycleComponent (eComp none) := fun h ↦ by
      have := hcyc0.mp h; simp at this
    have hfilt : Finset.univ.filter M.IsCycleComponent = base := by
      ext D; rcases eComp.surjective D with ⟨_ | C, rfl⟩
      · simp [base, hnot0]
      · simp [base, hcyc_some C, eComp.injective.eq_iff]
    rw [hfilt, hbase_card]; simp
  · have h0 : M.IsCycleComponent (eComp none) := hcyc0.mpr rfl
    have hfilt : Finset.univ.filter M.IsCycleComponent = insert (eComp none) base := by
      ext D; rcases eComp.surjective D with ⟨_ | C, rfl⟩
      · simp [h0]
      · simp [base, hcyc_some C, eComp.injective.eq_iff]
    rw [hfilt, Finset.card_insert_of_notMem hnot_mem, hbase_card]; simp [Nat.add_comm]

private lemma meanderIndex_peel_path {m n : ℕ} (M : Meander n) (M' : Meander m)
    (ι : Fin m ↪ Fin n) (r₀ : Fin n)
    (hup : ∀ u : Fin m, M.upperArc (ι u) = ι (M'.upperArc u))
    (hlo : ∀ u : Fin m, M.lowerArc (ι u) = ι (M'.lowerArc u))
    (hr₀_not : r₀ ∉ Set.range ι)
    (hr₀ : ∀ x : Fin n, x ∉ Set.range ι → M.meanderGraph.Reachable r₀ x)
    (hfix : ∃ w : Fin n, w ∉ Set.range ι ∧ (M.upperArc w = w ∨ M.lowerArc w = w)) :
    M.meanderIndex = M'.meanderIndex + 1 := by
  have haux := meanderIndex_peel_aux M M' ι r₀ hup hlo hr₀_not hr₀
  have hnotCyc : ¬ M.IsCycleComponent (M.meanderGraph.connectedComponentMk r₀) := by
    intro hcyc; rcases hfix with ⟨w, hw, hfw⟩
    have hmem : w ∈ (M.meanderGraph.connectedComponentMk r₀).supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact (hr₀ w hw).symm
    rw [Meander.isCycleComponent_def] at hcyc
    rcases hfw with hu | hl <;> [exact (hcyc w hmem).1 hu; exact (hcyc w hmem).2 hl]
  have hcyc := haux.2 false ⟨fun h ↦ absurd h hnotCyc, fun h ↦ by simp at h⟩
  change M.cycleCount = M'.cycleCount + 0 at hcyc
  rw [M.meanderIndex_eq_card_components_add_cycleCount,
    M'.meanderIndex_eq_card_components_add_cycleCount, haux.1, hcyc]
  omega

private lemma meanderIndex_peel_cycle {m n : ℕ} (M : Meander n) (M' : Meander m)
    (ι : Fin m ↪ Fin n) (r₀ : Fin n)
    (hup : ∀ u : Fin m, M.upperArc (ι u) = ι (M'.upperArc u))
    (hlo : ∀ u : Fin m, M.lowerArc (ι u) = ι (M'.lowerArc u))
    (hr₀_not : r₀ ∉ Set.range ι)
    (hr₀ : ∀ x : Fin n, x ∉ Set.range ι → M.meanderGraph.Reachable r₀ x)
    (hnoFix : ∀ w : Fin n, w ∉ Set.range ι → M.upperArc w ≠ w ∧ M.lowerArc w ≠ w) :
    M.meanderIndex = M'.meanderIndex + 2 := by
  have haux := meanderIndex_peel_aux M M' ι r₀ hup hlo hr₀_not hr₀
  have hCyc : M.IsCycleComponent (M.meanderGraph.connectedComponentMk r₀) := by
    rw [Meander.isCycleComponent_def]; intro w hw
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hw
    refine hnoFix w fun ⟨u, hu⟩ ↦ ?_
    subst hu; rcases reachable_embed_bwd M M' ι hup hlo hw with ⟨v, hv, _⟩
    exact hr₀_not ⟨v, hv.symm⟩
  have hcyc := haux.2 true ⟨fun _ ↦ rfl, fun _ ↦ hCyc⟩
  change M.cycleCount = M'.cycleCount + 1 at hcyc
  rw [M.meanderIndex_eq_card_components_add_cycleCount,
    M'.meanderIndex_eq_card_components_add_cycleCount, haux.1, hcyc]
  omega

private lemma meanderIndex_contract {m n : ℕ} (M : Meander n) (M' : Meander m)
    (ι : Fin m ↪ Fin n) (pivot : Fin m) (r₀ : Fin n)
    (hup : ∀ u : Fin m, M.upperArc (ι u) = ι (M'.upperArc u))
    (hlo : ∀ u : Fin m, u ≠ pivot → M.lowerArc (ι u) = ι (M'.lowerArc u))
    (hpiv' : M'.lowerArc pivot = pivot) (hpiv : M.lowerArc (ι pivot) ∉ Set.range ι)
    (hr₀_not : r₀ ∉ Set.range ι)
    (hr₀ : ∀ x : Fin n, x ∉ Set.range ι → M.meanderGraph.Reachable (ι pivot) x)
    (hfix : M.upperArc r₀ = r₀ ∨ M.lowerArc r₀ = r₀) :
    M.meanderIndex = M'.meanderIndex := by
  classical
  let proj : Fin n → Fin m := fun x ↦
    if hx : ∃ u : Fin m, ι u = x then Classical.choose hx else pivot
  have hproj_ι : ∀ u : Fin m, proj (ι u) = u := fun u ↦ by
    dsimp only [proj]; split_ifs with hex
    · exact ι.injective (Classical.choose_spec hex)
    · exact absurd ⟨u, rfl⟩ hex
  have hproj_not : ∀ x : Fin n, x ∉ Set.range ι → proj x = pivot := fun x hx ↦
    dite_eq_right_iff.mpr fun hex ↦ absurd hex hx
  have hadj_fwd : ∀ {u v : Fin m}, M'.meanderGraph.Adj u v → M.meanderGraph.Adj (ι u) (ι v) := by
    intro u v hadj; rw [Meander.meanderGraph_adj] at hadj ⊢
    rcases hadj with ⟨hne, hu | hl⟩
    · exact ⟨fun h ↦ hne (ι.injective h), Or.inl (by rw [hup, hu])⟩
    · have hupiv : u ≠ pivot := fun h ↦ hne (by rw [← hl, h, hpiv'])
      exact ⟨fun h ↦ hne (ι.injective h), Or.inr (by rw [hlo u hupiv, hl])⟩
  have hreach_fwd {u v : Fin m} :=
    @reachable_of_adj_mono m n M M' ι hadj_fwd u v
  have hadj_bwd_aux : ∀ {a b : Fin n},
      M.meanderGraph.Adj a b → proj a = proj b ∨ M'.meanderGraph.Adj (proj a) (proj b) := by
    have hcase : ∀ (u : Fin m) (b : Fin n), b ∉ Set.range ι →
        M.meanderGraph.Adj (ι u) b → u = pivot := by
      intro u b hb hadj; rw [Meander.meanderGraph_adj] at hadj
      rcases hadj with ⟨_, hu | hl⟩
      · exact absurd ⟨M'.upperArc u, (hup u).symm.trans hu⟩ hb
      · by_contra hupiv; exact hb ⟨M'.lowerArc u, (hlo u hupiv).symm.trans hl⟩
    intro a b hadj; have hadj' := hadj; rw [Meander.meanderGraph_adj] at hadj
    rcases hadj with ⟨hne, hab⟩
    by_cases ha : a ∈ Set.range ι <;> by_cases hb : b ∈ Set.range ι
    · rcases ha with ⟨u, rfl⟩; rcases hb with ⟨v, rfl⟩
      rw [hproj_ι, hproj_ι]; right; rw [Meander.meanderGraph_adj]
      refine ⟨fun h ↦ hne (congr_arg ι h), ?_⟩
      rcases hab with hu | hl
      · exact Or.inl (ι.injective ((hup u).symm.trans hu))
      · have hupiv : u ≠ pivot := fun h ↦ by subst h; exact hpiv ⟨v, hl.symm⟩
        exact Or.inr (ι.injective ((hlo u hupiv).symm.trans hl))
    · rcases ha with ⟨u, rfl⟩
      rw [hproj_ι, hproj_not b hb, hcase u b hb hadj']; exact .inl rfl
    · rcases hb with ⟨v, rfl⟩
      rw [hproj_not a ha, hproj_ι, hcase v a ha hadj'.symm]; exact .inl rfl
    · rw [hproj_not a ha, hproj_not b hb]; exact .inl rfl
  have hreach_bwd : ∀ {a b : Fin n},
      M.meanderGraph.Reachable a b → M'.meanderGraph.Reachable (proj a) (proj b) := by
    intro a b hab; rw [SimpleGraph.reachable_iff_reflTransGen] at hab
    induction hab with
    | refl => rfl
    | @tail _ _ _ hcd ih =>
      rcases hadj_bwd_aux hcd with heq | hadj
      · rwa [heq] at ih
      · exact ih.trans hadj.reachable
  let eComp : M'.meanderGraph.ConnectedComponent ≃ M.meanderGraph.ConnectedComponent :=
    { toFun := Quot.lift (fun u ↦ M.meanderGraph.connectedComponentMk (ι u)) fun _ _ h ↦
        Quot.sound (hreach_fwd h)
      invFun := Quot.lift (fun x ↦ M'.meanderGraph.connectedComponentMk (proj x)) fun _ _ h ↦
        Quot.sound (hreach_bwd h)
      left_inv := SimpleGraph.ConnectedComponent.ind fun u ↦ by
        change M'.meanderGraph.connectedComponentMk (proj (ι u)) = _; rw [hproj_ι]
      right_inv := SimpleGraph.ConnectedComponent.ind fun x ↦ by
        by_cases hx : x ∈ Set.range ι
        · rcases hx with ⟨u, rfl⟩
          change M.meanderGraph.connectedComponentMk (ι (proj (ι u))) = _; rw [hproj_ι]
        · change M.meanderGraph.connectedComponentMk (ι (proj x)) = _
          rw [hproj_not x hx]; exact Quot.sound (hr₀ x hx) }
  refine meanderIndex_eq_of_componentEquiv M M' eComp
    (SimpleGraph.ConnectedComponent.ind fun u ↦ ?_)
  change M.IsCycleComponent (M.meanderGraph.connectedComponentMk (ι u)) ↔
    M'.IsCycleComponent (M'.meanderGraph.connectedComponentMk u)
  simp only [Meander.isCycleComponent_def, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro h v hv
    have hιv := h (ι v) (hreach_fwd hv.symm).symm
    have hvpiv : v ≠ pivot := fun hpeq ↦ by
      subst hpeq
      have hr := h r₀ ((hreach_fwd hv.symm).trans (hr₀ r₀ hr₀_not)).symm
      rcases hfix with hfix | hfix <;> [exact hr.1 hfix; exact hr.2 hfix]
    exact ⟨fun h1 ↦ hιv.1 (by rw [hup, h1]), fun h2 ↦ hιv.2 (by rw [hlo v hvpiv, h2])⟩
  · intro h y hy
    have hpy : M'.meanderGraph.Reachable u (proj y) := by simpa [hproj_ι] using hreach_bwd hy.symm
    have hy_range : y ∈ Set.range ι := by
      by_contra hnot; rw [hproj_not y hnot] at hpy; exact (h pivot hpy.symm).2 hpiv'
    rcases hy_range with ⟨v, rfl⟩; rw [hproj_ι] at hpy
    have hv := h v hpy.symm
    have hvpiv : v ≠ pivot := fun hpeq ↦ by subst hpeq; exact hv.2 hpiv'
    simpa only [hup, hlo v hvpiv, ne_eq, ι.apply_eq_iff_eq] using hv

/-! ### Reversal symmetry and `listArcVal` shifting helpers -/

private lemma listArcVal_reverse :
    ∀ {L : List ℕ} {k : ℕ}, k < L.sum →
      listArcVal L.reverse (L.sum - 1 - k) = L.sum - 1 - listArcVal L k
  | [], _, hk => by simp at hk
  | b :: bs, k, hk => by
    simp only [List.sum_cons, List.reverse_cons] at hk ⊢
    by_cases hkb : k < b
    · have hsum : b + bs.sum - 1 - k = bs.sum + (b - 1 - k) := by omega
      have hnotlt : ¬ bs.sum + (b - 1 - k) < bs.reverse.sum := by
        rw [List.sum_reverse]; omega
      rw [hsum, listArcVal_append, ite_eq_right_iff.mpr (fun h ↦ absurd h hnotlt),
        List.sum_reverse, show bs.sum + (b - 1 - k) - bs.sum = b - 1 - k by omega]
      simp [show b - 1 - k < b by omega, listArcVal_cons, hkb]
      omega
    · have hlt : b + bs.sum - 1 - k < bs.reverse.sum := by
        rw [List.sum_reverse]; omega
      rw [listArcVal_append, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
        show b + bs.sum - 1 - k = bs.sum - 1 - (k - b) by omega,
        listArcVal_reverse (by omega)]
      have hlt' := listArcVal_lt (by omega : k - b < bs.sum)
      simp only [listArcVal_cons, hkb, ↓reduceIte]
      omega

private def revComp {n : ℕ} (c : Composition n) : Composition n where
  blocks := c.blocks.reverse
  blocks_pos hx := c.blocks_pos (List.mem_reverse.mp hx)
  blocks_sum := by rw [List.sum_reverse, c.blocks_sum]

@[simp]
private lemma blocks_revComp {n : ℕ} (c : Composition n) :
    (revComp c).blocks = c.blocks.reverse := rfl

private lemma revComp_revComp {n : ℕ} (c : Composition n) : revComp (revComp c) = c := by ext1; simp

private lemma revComp_single {n : ℕ} (hn : 0 < n) :
    revComp (Composition.single n hn) = Composition.single n hn := by ext1; simp

private lemma hasPartsIn_revComp_iff {J : Set ℕ} {n : ℕ} (c : Composition n) :
    HasPartsIn J (revComp c) ↔ HasPartsIn J c := by simp [hasPartsIn_iff]

private def revMeander {n : ℕ} (M : Meander n) : Meander n := ⟨revComp M.upper, revComp M.lower⟩

private lemma revMeander_revMeander {n : ℕ} (M : Meander n) : revMeander (revMeander M) = M := by
  cases M; simp [revMeander, revComp_revComp]

private lemma revMeander_meanderIndex {n : ℕ} (M : Meander n) :
    (revMeander M).meanderIndex = M.meanderIndex := by
  refine meanderIndex_of_iso (revMeander M) M Fin.revPerm ?_ ?_ <;>
  · intro u; apply Fin.ext
    simp only [Fin.revPerm_apply, Fin.val_rev, Meander.upperArc_def, Meander.lowerArc_def,
      coe_compArcPerm_apply, revMeander, blocks_revComp]
    have hu_lt := u.isLt
    first
    | (have hs := M.upper.blocks_sum
       have hrev := listArcVal_reverse (L := M.upper.blocks) (k := u.val) (by omega)
       have hlt := listArcVal_lt (L := M.upper.blocks) (k := u.val) (by omega)
       rw [hs] at hrev hlt; rw [show n - (u.val + 1) = n - 1 - u.val by omega, hrev]; omega)
    | (have hs := M.lower.blocks_sum
       have hrev := listArcVal_reverse (L := M.lower.blocks) (k := u.val) (by omega)
       have hlt := listArcVal_lt (L := M.lower.blocks) (k := u.val) (by omega)
       rw [hs] at hrev hlt; rw [show n - (u.val + 1) = n - 1 - u.val by omega, hrev]; omega)

/-- Singleton prefix `[a] <+: L` iff `L.head? = some a`. -/
theorem headPrefix_iff_head? {a : ℕ} {L : List ℕ} : [a] <+: L ↔ L.head? = some a := by
  cases L <;> simp [List.cons_prefix_iff]

/-- Any nonempty list splits into an initial prefix and its last element. -/
theorem list_exists_snoc : ∀ {L : List ℕ}, L ≠ [] → ∃ mid b, L = mid ++ [b]
  | [], h => absurd rfl h
  | [b], _ => ⟨[], b, rfl⟩
  | x :: y :: zs, _ =>
    let ⟨m, b, h⟩ := list_exists_snoc (L := y :: zs) (by simp)
    ⟨x :: m, b, by rw [h]; rfl⟩

/-- Any list of length at least `2` splits into head, middle, and last element. -/
theorem list_split_two_le {L : List ℕ} (hlen : 2 ≤ L.length) :
    ∃ a mid b, L = a :: (mid ++ [b]) := by
  rcases L with _ | ⟨a, rest⟩
  · simp at hlen
  · rcases list_exists_snoc (L := rest) (fun h ↦ by subst h; simp at hlen) with ⟨mid, b, rfl⟩
    exact ⟨a, mid, b, rfl⟩

private lemma listArcVal_append_of_lt {L₁ L₂ : List ℕ} {k : ℕ} (hk : k < L₁.sum) :
    listArcVal (L₁ ++ L₂) k = listArcVal L₁ k := by
  rw [listArcVal_append, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]

private lemma listArcVal_append_ge {L₁ L₂ : List ℕ} {k : ℕ} (hk : L₁.sum ≤ k) :
    listArcVal (L₁ ++ L₂) k = L₁.sum + listArcVal L₂ (k - L₁.sum) := by
  rw [listArcVal_append, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

private lemma listArcVal_cons_ge {b : ℕ} {bs : List ℕ} {k : ℕ} (hk : b ≤ k) :
    listArcVal (b :: bs) k = b + listArcVal bs (k - b) := by
  rw [listArcVal_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

/-- Reversal bijection equating `[1]...2` and `[2]...1` meanders in `rOneTwoMeanders n`. -/
theorem rOneTwoCount_one_two_eq_sOneTwoCount (n k : ℕ) :
    ((rOneTwoMeanders n).filter fun M ↦
      [1] <+: M.lower.blocks ∧ M.lower.blocks.getLast? = some 2 ∧ M.meanderIndex = k).card =
      sOneTwoCount n k := by
  classical
  rw [sOneTwoCount_def]
  refine Finset.card_bij (fun M _ ↦ revMeander M) (fun M hM ↦ ?_)
    (fun M₁ _ M₂ _ heq ↦ by simpa [revMeander_revMeander] using congr_arg revMeander heq)
    (fun M' hM' ↦ ⟨revMeander M', ?_, revMeander_revMeander M'⟩)
  · simp only [Finset.mem_filter, mem_rOneTwoMeanders_iff, mem_sOneTwoMeanders_iff,
      headPrefix_iff_head?, revMeander, blocks_revComp] at hM ⊢
    rcases hM with ⟨⟨hU, hL⟩, hhead, hlast, hidx⟩
    exact ⟨⟨⟨fun hn ↦ by rw [hU hn, revComp_single], (hasPartsIn_revComp_iff _).mpr hL⟩,
      by simpa [List.head?_reverse] using hlast, by simpa [List.getLast?_reverse] using hhead⟩,
      by simpa [revMeander] using (revMeander_meanderIndex M).trans hidx⟩
  · simp only [Finset.mem_filter, mem_rOneTwoMeanders_iff, mem_sOneTwoMeanders_iff,
      headPrefix_iff_head?, revMeander, blocks_revComp] at hM' ⊢
    rcases hM' with ⟨⟨⟨hU, hL⟩, hhead, hlast⟩, hidx⟩
    exact ⟨⟨fun hn ↦ by rw [hU hn, revComp_single], (hasPartsIn_revComp_iff _).mpr hL⟩,
      by simpa [List.head?_reverse] using hlast, by simpa [List.getLast?_reverse] using hhead,
      by simpa [revMeander] using (revMeander_meanderIndex M').trans hidx⟩

/-! ### Structural partitions and recurrences for `r_{n,k}` and `s_{n,k}` -/

/-- Every element of a list with entries in `{1, 2}` equals `1` or `2`. -/
theorem hasPartsIn_one_two_of_mem {L : List ℕ} (hmem : ∀ b ∈ L, b ∈ ({1, 2} : Set ℕ)) :
    ∀ b ∈ L, b = 1 ∨ b = 2 := fun b hb ↦ by simpa using hmem b hb

/-- A list with entries in `{1, 2}` and sum at least `3` has length at least `2`. -/
theorem length_ge_two_of_sum_ge_three {L : List ℕ}
    (h12 : ∀ b ∈ L, b ∈ ({1, 2} : Set ℕ)) (hsum : 3 ≤ L.sum) : 2 ≤ L.length := by
  by_contra hlt
  rcases L with _ | ⟨b, _ | _⟩
  · simp at hsum
  · rcases hasPartsIn_one_two_of_mem h12 b (by simp) with rfl | rfl <;> simp at hsum
  · simp at hlt

/-- Positivity of entries in `pre ++ (mid ++ suf)`. -/
theorem pos_wrap {pre suf mid : List ℕ} (hpre : ∀ x ∈ pre, 0 < x)
    (hsuf : ∀ x ∈ suf, 0 < x) (hmid : ∀ x ∈ mid, 0 < x) :
    ∀ x ∈ pre ++ (mid ++ suf), 0 < x := by
  simp only [List.mem_append]
  rintro x (hx | hx | hx) <;> [exact hpre x hx; exact hmid x hx; exact hsuf x hx]

private def shiftEmb (m n off : ℕ) (hm : m + off ≤ n) : Fin m ↪ Fin n where
  toFun u := ⟨off + u.val, by have := u.isLt; omega⟩
  inj' _ _ h := Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)

@[simp]
private lemma shiftEmb_val {m n off : ℕ} (hm : m + off ≤ n) (u : Fin m) :
    (shiftEmb m n off hm u : ℕ) = off + u.val := rfl

private lemma shiftEmb_not_mem_of_lt {m n off : ℕ} (hm : m + off ≤ n) {x : Fin n}
    (hx : (x : ℕ) < off) : x ∉ Set.range (shiftEmb m n off hm) := by
  rintro ⟨u, hu⟩; have := congr_arg Fin.val hu; rw [shiftEmb_val] at this; omega

private lemma shiftEmb_not_mem_of_le {m n off : ℕ} (hm : m + off ≤ n) {x : Fin n}
    (hx : m + off ≤ (x : ℕ)) : x ∉ Set.range (shiftEmb m n off hm) := by
  rintro ⟨u, hu⟩; have := u.isLt; have := congr_arg Fin.val hu; rw [shiftEmb_val] at this; omega

private lemma not_mem_range_shiftEmb {m n off : ℕ} (hm : m + 2 * off = n) (hle : m + off ≤ n)
    {x : Fin n} (hx : x ∉ Set.range (shiftEmb m n off hle)) : x.val < off ∨ n - off ≤ x.val := by
  by_contra h
  exact hx ⟨⟨x.val - off, by omega⟩, Fin.ext (by rw [shiftEmb_val]; dsimp; omega)⟩

/-- Single-part composition of `m` for `m > 0`, and the empty composition for `m = 0`. -/
def optSingleComp (m : ℕ) : Composition m :=
  if hm : 0 < m then Composition.single m hm else Composition.ones m

@[simp]
theorem optSingleComp_of_pos {m : ℕ} (hm : 0 < m) :
    optSingleComp m = Composition.single m hm := by
  simp [optSingleComp, hm]

@[simp]
theorem optSingleComp_zero : optSingleComp 0 = Composition.ones 0 := by
  simp [optSingleComp]

private lemma compArcPerm_optSingleComp {m : ℕ} (v : Fin m) :
    compArcPerm (optSingleComp m) v = v.rev := by
  have hm : 0 < m := Nat.zero_lt_of_lt v.isLt; simp [optSingleComp, hm]

private lemma upperArc_optSingle_embed {m n : ℕ} (off : ℕ) (hn : 0 < n) (M : Meander n)
    (M' : Meander m) (hM : M.upper = Composition.single n hn)
    (hM' : M'.upper = optSingleComp m) (hm : m + 2 * off = n) (hle : m + off ≤ n) :
    ∀ u : Fin m, M.upperArc (shiftEmb m n off hle u) = shiftEmb m n off hle (M'.upperArc u) := by
  intro u; apply Fin.ext; have hu := u.isLt
  rw [Meander.upperArc_def, Meander.upperArc_def, hM, hM', compArcPerm_single,
    compArcPerm_optSingleComp]
  simp only [shiftEmb_val, Fin.val_rev]; omega

private lemma lowerArc_wrap_embed {m n : ℕ} (pre mid suf : List ℕ)
    (hpre : ∀ x ∈ pre, 0 < x) (hsuf : ∀ x ∈ suf, 0 < x) (hmid : ∀ x ∈ mid, 0 < x)
    (hm : mid.sum = m) (hsum : (pre ++ (mid ++ suf)).sum = n) (hle : m + pre.sum ≤ n)
    (M : Meander n) (M' : Meander m)
    (hML : M.lower = (compOfList (pre ++ (mid ++ suf)) (pos_wrap hpre hsuf hmid)).cast hsum)
    (hM'L : M'.lower = (compOfList mid hmid).cast hm) :
    ∀ u : Fin m, M.lowerArc (shiftEmb m n pre.sum hle u) =
      shiftEmb m n pre.sum hle (M'.lowerArc u) := by
  intro u; apply Fin.ext; have hu := u.isLt
  simp only [hML, hM'L, Meander.lowerArc_def, coe_compArcPerm_apply,
    Composition.cast_blocks, blocks_compOfList, shiftEmb_val]
  rw [listArcVal_append_ge (by omega), Nat.add_sub_cancel_left,
    listArcVal_append_of_lt (by omega)]

private lemma upperArc_single_val {n : ℕ} {M : Meander n} (hn : 0 < n)
    (hMU : M.upper = Composition.single n hn) (v : Fin n) :
    (M.upperArc v : ℕ) = n - 1 - v.val := by
  have := v.isLt; simp [Meander.upperArc_def, hMU, compArcPerm_single, Fin.val_rev]; omega

private lemma lowerArc_wrap_val {n : ℕ} {M : Meander n} (pre mid suf : List ℕ)
    {hpos : ∀ x ∈ pre ++ (mid ++ suf), 0 < x} (hsum : (pre ++ (mid ++ suf)).sum = n)
    (hML : M.lower = (compOfList (pre ++ (mid ++ suf)) hpos).cast hsum) (v : Fin n) :
    (M.lowerArc v : ℕ) =
      if v.val < pre.sum then listArcVal pre v.val
      else if v.val < pre.sum + mid.sum then pre.sum + listArcVal mid (v.val - pre.sum)
      else pre.sum + mid.sum + listArcVal suf (v.val - (pre.sum + mid.sum)) := by
  simp only [Meander.lowerArc_def, hML, coe_compArcPerm_apply, Composition.cast_blocks,
    blocks_compOfList]
  split_ifs with h1 h2
  · exact listArcVal_append_of_lt (by simpa using h1)
  · rw [listArcVal_append_ge (by omega), listArcVal_append_of_lt (by omega)]
  · rw [listArcVal_append_ge (by omega), listArcVal_append_ge (by omega), Nat.sub_sub]; omega

/-- Peeling outer `1, 1` parts drops `n` by `2` and index by `1`. -/
theorem peel_one_one_index {n : ℕ} (hn : 3 ≤ n) (mid : List ℕ)
    (hsum : mid.sum = n - 2) (hpos : ∀ x ∈ mid, 0 < x) :
    let M : Meander n := ⟨Composition.single n (by omega),
      (compOfList ([1] ++ (mid ++ [1])) (pos_wrap (by decide) (by decide) hpos)).cast
        (by simp [hsum]; omega)⟩
    let M' : Meander (n - 2) := ⟨optSingleComp (n - 2), (compOfList mid hpos).cast hsum⟩
    M.meanderIndex = M'.meanderIndex + 1 := by
  intro M M'; let ι := shiftEmb (n - 2) n 1 (by omega)
  have hup_val := upperArc_single_val (M := M) (by omega) rfl
  have hlo_val := lowerArc_wrap_val (M := M) [1] mid [1] (by simp [hsum]; omega) rfl
  let v₀ : Fin n := ⟨0, by omega⟩; let vn1 : Fin n := ⟨n - 1, by omega⟩
  have hup0 : M.upperArc v₀ = vn1 := Fin.ext (by rw [hup_val]; dsimp [v₀, vn1])
  have hlo_last : M.lowerArc vn1 = vn1 := Fin.ext (by
    rw [hlo_val]; simp [hsum, vn1, show ¬ n - 1 < 1 by omega,
      show ¬ n - 1 < 1 + (n - 2) by omega, show n - 1 - (1 + (n - 2)) = 0 by omega,
      show listArcVal [1] 0 = 0 by decide]
    omega)
  refine meanderIndex_peel_path M M' ι v₀
    (upperArc_optSingle_embed 1 (by omega) M M' rfl rfl (by omega) (by omega))
    (lowerArc_wrap_embed [1] mid [1] (by decide) (by decide) hpos hsum (by simp [hsum]; omega)
      (by simp; omega) M M' rfl rfl)
    (shiftEmb_not_mem_of_lt _ (by dsimp [v₀]; omega)) (fun x hx ↦ ?_)
    ⟨vn1, shiftEmb_not_mem_of_le _ (by dsimp [vn1]; omega), Or.inr hlo_last⟩
  have := x.isLt
  rcases not_mem_range_shiftEmb (by omega) _ hx with h | h
  · rw [show x = v₀ from Fin.ext (by dsimp [v₀]; omega)]
  · rw [show x = vn1 from Fin.ext (by dsimp [vn1]; omega), ← hup0]; exact M.reachable_upperArc v₀

/-- Peeling outer `2, 2` parts drops `n` by `4` and index by `2`. -/
theorem peel_two_two_index {n : ℕ} (hn : 4 ≤ n) (mid : List ℕ)
    (hsum : mid.sum = n - 4) (hpos : ∀ x ∈ mid, 0 < x) :
    let M : Meander n := ⟨Composition.single n (by omega),
      (compOfList ([2] ++ (mid ++ [2])) (pos_wrap (by decide) (by decide) hpos)).cast
        (by simp [hsum]; omega)⟩
    let M' : Meander (n - 4) := ⟨optSingleComp (n - 4), (compOfList mid hpos).cast hsum⟩
    M.meanderIndex = M'.meanderIndex + 2 := by
  intro M M'; let ι := shiftEmb (n - 4) n 2 (by omega)
  have hup_val := upperArc_single_val (M := M) (by omega) rfl
  have hlo_val := lowerArc_wrap_val (M := M) [2] mid [2] (by simp [hsum]; omega) rfl
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  let vn2 : Fin n := ⟨n - 2, by omega⟩; let vn1 : Fin n := ⟨n - 1, by omega⟩
  have hlo_0 : M.lowerArc v₀ = v₁ := Fin.ext (by
    rw [hlo_val]; simp [v₀, v₁, show listArcVal [2] 0 = 1 by decide])
  have hup_0 : M.upperArc v₀ = vn1 := Fin.ext (by rw [hup_val]; dsimp [v₀, vn1])
  have hlo_n1 : M.lowerArc vn1 = vn2 := Fin.ext (by
    rw [hlo_val]; simp [hsum, vn1, vn2, show ¬ n - 1 < 2 by omega,
      show ¬ n - 1 < 2 + (n - 4) by omega, show n - 1 - (2 + (n - 4)) = 1 by omega,
      show listArcVal [2] 1 = 0 by decide]; omega)
  refine meanderIndex_peel_cycle M M' ι v₀
    (upperArc_optSingle_embed 2 (by omega) M M' rfl rfl (by omega) (by omega))
    (lowerArc_wrap_embed [2] mid [2] (by decide) (by decide) hpos hsum (by simp [hsum]; omega)
      (by simp; omega) M M' rfl rfl)
    (shiftEmb_not_mem_of_lt _ (by dsimp [v₀]; omega)) (fun x hx ↦ ?_) (fun w hw ↦ ?_)
  · rcases not_mem_range_shiftEmb (by omega) _ hx with h | h
    · by_cases hx0 : x.val = 0
      · rw [show x = v₀ from Fin.ext hx0]
      · rw [show x = v₁ from Fin.ext (by dsimp [v₁]; omega), ← hlo_0]; exact M.reachable_lowerArc v₀
    · by_cases hxn1 : x.val = n - 1
      · rw [show x = vn1 from Fin.ext hxn1, ← hup_0]; exact M.reachable_upperArc v₀
      · rw [show x = vn2 from Fin.ext (by have := x.isLt; dsimp [vn2]; omega), ← hlo_n1, ← hup_0]
        exact (M.reachable_upperArc v₀).trans (M.reachable_lowerArc _)
  · refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hval := congr_arg Fin.val heq; rw [hup_val] at hval; have hlt := w.isLt
      rcases not_mem_range_shiftEmb (by omega) _ hw with h | h <;> omega
    · have hval := congr_arg Fin.val heq; rw [hlo_val] at hval; have hlt := w.isLt
      rcases not_mem_range_shiftEmb (by omega) _ hw with h | h
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (by simpa using h) hc] at hval
        simp [listArcVal_cons] at hval; split_ifs at hval <;> omega
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (by simpa using show ¬ w.val < 2 by omega),
          ite_eq_right_iff.mpr fun hc ↦
            absurd hc (by simpa [hsum] using show ¬ w.val < 2 + (n - 4) by omega)] at hval
        simp [hsum, listArcVal_cons] at hval; split_ifs at hval <;> omega

/-- Peeling outer `2` and `1, 1` drops `n` by `4` and index by `1`. -/
theorem peel_two_one_one_index {n : ℕ} (hn : 4 ≤ n) (mid : List ℕ)
    (hsum : mid.sum = n - 4) (hpos : ∀ x ∈ mid, 0 < x) :
    let M : Meander n := ⟨Composition.single n (by omega),
      (compOfList ([2] ++ (mid ++ [1, 1])) (pos_wrap (by decide) (by decide) hpos)).cast
        (by simp [hsum]; omega)⟩
    let M' : Meander (n - 4) := ⟨optSingleComp (n - 4), (compOfList mid hpos).cast hsum⟩
    M.meanderIndex = M'.meanderIndex + 1 := by
  intro M M'; let ι := shiftEmb (n - 4) n 2 (by omega)
  have hup_val := upperArc_single_val (M := M) (by omega) rfl
  have hlo_val := lowerArc_wrap_val (M := M) [2] mid [1, 1] (by simp [hsum]; omega) rfl
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  let vn2 : Fin n := ⟨n - 2, by omega⟩; let vn1 : Fin n := ⟨n - 1, by omega⟩
  have hlo_0 : M.lowerArc v₀ = v₁ := Fin.ext (by
    rw [hlo_val]; simp [v₀, v₁, show listArcVal [2] 0 = 1 by decide])
  have hup_0 : M.upperArc v₀ = vn1 := Fin.ext (by rw [hup_val]; dsimp [v₀, vn1])
  have hup_1 : M.upperArc v₁ = vn2 := Fin.ext (by rw [hup_val]; dsimp [v₁, vn2]; omega)
  have hlo_n1 : M.lowerArc vn1 = vn1 := Fin.ext (by
    rw [hlo_val]; simp [hsum, vn1, show ¬ n - 1 < 2 by omega,
      show ¬ n - 1 < 2 + (n - 4) by omega, show n - 1 - (2 + (n - 4)) = 1 by omega,
      show listArcVal [1, 1] 1 = 1 by decide]; omega)
  refine meanderIndex_peel_path M M' ι v₀
    (upperArc_optSingle_embed 2 (by omega) M M' rfl rfl (by omega) (by omega))
    (lowerArc_wrap_embed [2] mid [1, 1] (by decide) (by decide) hpos hsum (by simp [hsum]; omega)
      (by simp; omega) M M' rfl rfl)
    (shiftEmb_not_mem_of_lt _ (by dsimp [v₀]; omega)) (fun x hx ↦ ?_)
    ⟨vn1, shiftEmb_not_mem_of_le _ (by dsimp [vn1]; omega), Or.inr hlo_n1⟩
  rcases not_mem_range_shiftEmb (by omega) _ hx with h | h
  · by_cases hx0 : x.val = 0
    · rw [show x = v₀ from Fin.ext hx0]
    · rw [show x = v₁ from Fin.ext (by dsimp [v₁]; omega), ← hlo_0]; exact M.reachable_lowerArc v₀
  · by_cases hxn1 : x.val = n - 1
    · rw [show x = vn1 from Fin.ext hxn1, ← hup_0]; exact M.reachable_upperArc v₀
    · rw [show x = vn2 from Fin.ext (by have := x.isLt; dsimp [vn2]; omega), ← hup_1, ← hlo_0]
      exact (M.reachable_lowerArc v₀).trans (M.reachable_upperArc _)

/-- Peeling outer `2, 1` and `2, 1` drops `n` by `6` and index by `1`. -/
theorem peel_two_one_two_one_index {n : ℕ} (hn : 6 ≤ n) (mid : List ℕ)
    (hsum : mid.sum = n - 6) (hpos : ∀ x ∈ mid, 0 < x) :
    let M : Meander n := ⟨Composition.single n (by omega),
      (compOfList ([2, 1] ++ (mid ++ [2, 1])) (pos_wrap (by decide) (by decide) hpos)).cast
        (by simp [hsum]; omega)⟩
    let M' : Meander (n - 6) := ⟨optSingleComp (n - 6), (compOfList mid hpos).cast hsum⟩
    M.meanderIndex = M'.meanderIndex + 1 := by
  intro M M'; let ι := shiftEmb (n - 6) n 3 (by omega)
  have hup_val := upperArc_single_val (M := M) (by omega) rfl
  have hlo_val := lowerArc_wrap_val (M := M) [2, 1] mid [2, 1] (by simp [hsum]; omega) rfl
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩; let vn3 : Fin n := ⟨n - 3, by omega⟩
  let vn2 : Fin n := ⟨n - 2, by omega⟩; let vn1 : Fin n := ⟨n - 1, by omega⟩
  have hlo_0 : M.lowerArc v₀ = v₁ := Fin.ext (by
    rw [hlo_val]; simp [v₀, v₁, show listArcVal [2, 1] 0 = 1 by decide])
  have hup_0 : M.upperArc v₀ = vn1 := Fin.ext (by rw [hup_val]; dsimp [v₀, vn1])
  have hup_1 : M.upperArc v₁ = vn2 := Fin.ext (by rw [hup_val]; dsimp [v₁, vn2]; omega)
  have hlo_n2 : M.lowerArc vn2 = vn3 := Fin.ext (by
    rw [hlo_val]; simp [hsum, vn2, vn3, show ¬ n - 2 < 3 by omega,
      show ¬ n - 2 < 3 + (n - 6) by omega, show n - 2 - (3 + (n - 6)) = 1 by omega,
      show listArcVal [2, 1] 1 = 0 by decide]; omega)
  have hup_n3 : M.upperArc vn3 = v₂ := Fin.ext (by rw [hup_val]; dsimp [vn3, v₂]; omega)
  have hlo_n1 : M.lowerArc vn1 = vn1 := Fin.ext (by
    rw [hlo_val]; simp [hsum, vn1, show ¬ n - 1 < 3 by omega,
      show ¬ n - 1 < 3 + (n - 6) by omega, show n - 1 - (3 + (n - 6)) = 2 by omega,
      show listArcVal [2, 1] 2 = 2 by decide]; omega)
  refine meanderIndex_peel_path M M' ι v₀
    (upperArc_optSingle_embed 3 (by omega) M M' rfl rfl (by omega) (by omega))
    (lowerArc_wrap_embed [2, 1] mid [2, 1] (by decide) (by decide) hpos hsum
      (by simp [hsum]; omega) (by simp; omega) M M' rfl rfl)
    (shiftEmb_not_mem_of_lt _ (by dsimp [v₀]; omega)) (fun x hx ↦ ?_)
    ⟨vn1, shiftEmb_not_mem_of_le _ (by dsimp [vn1]; omega), Or.inr hlo_n1⟩
  rcases not_mem_range_shiftEmb (by omega) _ hx with h | h
  · by_cases hx0 : x.val = 0
    · rw [show x = v₀ from Fin.ext hx0]
    · by_cases hx1 : x.val = 1
      · rw [show x = v₁ from Fin.ext hx1, ← hlo_0]; exact M.reachable_lowerArc v₀
      · rw [show x = v₂ from Fin.ext (by dsimp [v₂]; omega), ← hup_n3, ← hlo_n2, ← hup_1, ← hlo_0]
        exact (((M.reachable_lowerArc v₀).trans (M.reachable_upperArc _)).trans
          (M.reachable_lowerArc _)).trans (M.reachable_upperArc _)
  · by_cases hxn1 : x.val = n - 1
    · rw [show x = vn1 from Fin.ext hxn1, ← hup_0]; exact M.reachable_upperArc v₀
    · by_cases hxn2 : x.val = n - 2
      · rw [show x = vn2 from Fin.ext hxn2, ← hup_1, ← hlo_0]
        exact (M.reachable_lowerArc v₀).trans (M.reachable_upperArc _)
      · rw [show x = vn3 from Fin.ext (by have := x.isLt; dsimp [vn3]; omega),
          ← hlo_n2, ← hup_1, ← hlo_0]
        exact ((M.reachable_lowerArc v₀).trans (M.reachable_upperArc _)).trans
          (M.reachable_lowerArc _)

/-- Contracting `[2, 2] ++ mid ++ [2, 1]` to `[2] ++ mid ++ [1]` preserves index. -/
theorem contract_two_two_two_one_index {n : ℕ} (hn : 7 ≤ n) (mid : List ℕ)
    (hsum : mid.sum = n - 7) (hpos : ∀ x ∈ mid, 0 < x) :
    let M : Meander n := ⟨Composition.single n (by omega),
      (compOfList ([2, 2] ++ (mid ++ [2, 1])) (pos_wrap (by decide) (by decide) hpos)).cast
        (by simp [hsum]; omega)⟩
    let M' : Meander (n - 4) := ⟨Composition.single (n - 4) (by omega),
      (compOfList ([2] ++ (mid ++ [1])) (pos_wrap (by decide) (by decide) hpos)).cast
        (by simp [hsum]; omega)⟩
    M.meanderIndex = M'.meanderIndex := by
  intro M M'; let ι := shiftEmb (n - 4) n 2 (by omega)
  let pivot : Fin (n - 4) := ⟨n - 5, by omega⟩
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  let vn3 : Fin n := ⟨n - 3, by omega⟩; let vn2 : Fin n := ⟨n - 2, by omega⟩
  let vn1 : Fin n := ⟨n - 1, by omega⟩
  have hup_val := upperArc_single_val (M := M) (by omega) rfl
  have hup'_val := upperArc_single_val (M := M') (by omega) rfl
  have hlo_val := lowerArc_wrap_val (M := M) [2, 2] mid [2, 1] (by simp [hsum]; omega) rfl
  have hlo'_val := lowerArc_wrap_val (M := M') [2] mid [1] (by simp [hsum]; omega) rfl
  have hup : ∀ u : Fin (n - 4), M.upperArc (ι u) = ι (M'.upperArc u) := fun u ↦ Fin.ext (by
    have := u.isLt; simp only [ι, shiftEmb_val, hup_val, hup'_val]; omega)
  have hms : (2 :: mid).sum = n - 5 := by simp [hsum]; omega
  have hlo : ∀ u : Fin (n - 4), u ≠ pivot → M.lowerArc (ι u) = ι (M'.lowerArc u) := fun u hu ↦ by
    have hult := u.isLt; have hune : u.val ≠ n - 5 := fun h ↦ hu (Fin.ext h)
    have hu_lt : u.val < (2 :: mid).sum := by omega
    apply Fin.ext
    simp only [M, M', ι, Meander.lowerArc_def, coe_compArcPerm_apply, Composition.cast_blocks,
      blocks_compOfList, shiftEmb_val]
    rw [show ([2, 2] ++ (mid ++ [2, 1])) = 2 :: ((2 :: mid) ++ [2, 1]) by simp,
      show ([2] ++ (mid ++ [1])) = (2 :: mid) ++ [1] by simp,
      listArcVal_cons_ge (by omega), show 2 + u.val - 2 = u.val by omega,
      listArcVal_append_of_lt hu_lt, listArcVal_append_of_lt hu_lt]
  have hpiv' : M'.lowerArc pivot = pivot := Fin.ext (by
    rw [hlo'_val]; simp [hsum, pivot, show ¬ n - 5 < 2 by omega,
      show ¬ n - 5 < 2 + (n - 7) by omega, show n - 5 - (2 + (n - 7)) = 0 by omega,
      show listArcVal [1] 0 = 0 by decide]; omega)
  have hpiv : M.lowerArc (ι pivot) ∉ Set.range ι := by
    have hval : (M.lowerArc (ι pivot) : ℕ) = n - 2 := by
      rw [hlo_val]; simp [hsum, ι, pivot, show ¬ 2 + (n - 5) < 4 by omega,
        show ¬ 2 + (n - 5) < 4 + (n - 7) by omega,
        show 2 + (n - 5) - (4 + (n - 7)) = 0 by omega, show listArcVal [2, 1] 0 = 1 by decide]
      omega
    exact shiftEmb_not_mem_of_le _ (by rw [hval]; omega)
  have hn2n3 : M.lowerArc vn2 = vn3 := Fin.ext (by
    rw [hlo_val]; simp [hsum, vn2, vn3, show ¬ n - 2 < 4 by omega,
      show ¬ n - 2 < 4 + (n - 7) by omega, show n - 2 - (4 + (n - 7)) = 1 by omega,
      show listArcVal [2, 1] 1 = 0 by decide]; omega)
  have h01 : M.lowerArc v₀ = v₁ := Fin.ext (by
    rw [hlo_val]; simp [v₀, v₁, show listArcVal [2, 2] 0 = 1 by decide])
  have h0n1 : M.upperArc v₀ = vn1 := Fin.ext (by rw [hup_val]; dsimp [v₀, vn1])
  have h1n2 : M.upperArc v₁ = vn2 := Fin.ext (by rw [hup_val]; dsimp [v₁, vn2]; omega)
  have hn1_fix : M.lowerArc vn1 = vn1 := Fin.ext (by
    rw [hlo_val]; simp [hsum, vn1, show ¬ n - 1 < 4 by omega,
      show ¬ n - 1 < 4 + (n - 7) by omega, show n - 1 - (4 + (n - 7)) = 2 by omega,
      show listArcVal [2, 1] 2 = 2 by decide]; omega)
  refine meanderIndex_contract M M' ι pivot vn1 hup hlo hpiv' hpiv
    (shiftEmb_not_mem_of_le _ (by dsimp [vn1]; omega)) (fun x hx ↦ ?_) (Or.inr hn1_fix)
  have hιpiv : ι pivot = vn3 := Fin.ext (by dsimp [ι, pivot, vn3]; omega)
  have hrn3 : M.meanderGraph.Reachable (ι pivot) vn2 := by
    rw [hιpiv, ← hn2n3]; exact (M.reachable_lowerArc vn2).symm
  have hr1 : M.meanderGraph.Reachable (ι pivot) v₁ :=
    hrn3.trans (by rw [← h1n2]; exact (M.reachable_upperArc v₁).symm)
  have hr0 : M.meanderGraph.Reachable (ι pivot) v₀ :=
    hr1.trans (by rw [← h01]; exact (M.reachable_lowerArc v₀).symm)
  rcases not_mem_range_shiftEmb (by omega) _ hx with h | h
  · by_cases hx0 : x.val = 0
    · rwa [show x = v₀ from Fin.ext hx0]
    · rwa [show x = v₁ from Fin.ext (by dsimp [v₁]; omega)]
  · by_cases hxn1 : x.val = n - 1
    · rw [show x = vn1 from Fin.ext hxn1, ← h0n1]; exact hr0.trans (M.reachable_upperArc _)
    · rwa [show x = vn2 from Fin.ext (by have := x.isLt; dsimp [vn2]; omega)]


/-- Any meander in `rOneTwoMeanders m` has upper composition `optSingleComp m`. -/
theorem upper_eq_optSingleComp {m : ℕ} {M : Meander m} (hM : M ∈ rOneTwoMeanders m) :
    M.upper = optSingleComp m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext1; simp [(Composition.blocks_eq_nil M.upper).mpr rfl, optSingleComp]
  · have hMr := mem_rOneTwoMeanders_iff.mp hM; simp [optSingleComp, hm, hMr.1 hm]


private lemma single_optSingle_index :
    ∀ n : ℕ, (⟨optSingleComp n, optSingleComp n⟩ : Meander n).meanderIndex = n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · rw [Meander.meanderIndex_eq_compIndex]; decide
    · let m := n + 2
      let M : Meander m := ⟨optSingleComp m, optSingleComp m⟩
      let M' : Meander n := ⟨optSingleComp n, optSingleComp n⟩
      let ι := shiftEmb n m 1 (by omega)
      have harc : ∀ k (X : Meander k) (v : Fin k),
          X.upper = optSingleComp k → X.lower = optSingleComp k →
          X.upperArc v = v.rev ∧ X.lowerArc v = v.rev := fun k X v hu hl ↦ by
        simp [Meander.upperArc_def, Meander.lowerArc_def, hu, hl, compArcPerm_optSingleComp]
      have hup : ∀ u : Fin n, M.upperArc (ι u) = ι (M'.upperArc u) := fun u ↦ Fin.ext (by
        have := u.isLt
        rw [(harc m M _ rfl rfl).1, (harc n M' u rfl rfl).1]
        simp only [ι, shiftEmb_val, Fin.val_rev]; omega)
      have hlo : ∀ u : Fin n, M.lowerArc (ι u) = ι (M'.lowerArc u) := fun u ↦ Fin.ext (by
        have := u.isLt
        rw [(harc m M _ rfl rfl).2, (harc n M' u rfl rfl).2]
        simp only [ι, shiftEmb_val, Fin.val_rev]; omega)
      let v₀ : Fin m := ⟨0, by omega⟩; let vn1 : Fin m := ⟨m - 1, by omega⟩
      have hpeel := meanderIndex_peel_cycle M M' ι v₀ hup hlo
        (shiftEmb_not_mem_of_lt _ (by dsimp [v₀]; omega))
        (fun x hx ↦ by
          rcases not_mem_range_shiftEmb (by omega) _ hx with h | h
          · rw [show x = v₀ from Fin.ext (by dsimp [v₀]; omega)]
          · have h0 : M.upperArc v₀ = vn1 := Fin.ext (by
              rw [(harc m M v₀ rfl rfl).1]; simp [v₀, vn1, m])
            rw [show x = vn1 from Fin.ext (by have := x.isLt; dsimp [vn1]; omega), ← h0]
            exact M.reachable_upperArc v₀)
        (fun w hw ↦ by
          have := w.isLt
          rw [(harc m M w rfl rfl).1, (harc m M w rfl rfl).2]
          rcases not_mem_range_shiftEmb (by omega) _ hw with h | h <;>
            simp [Fin.ext_iff, m] <;> omega)
      exact hpeel.trans (congr_arg (· + 2) (ih n (by omega)))

/-- The meander `(n)/(n)` of length `n > 0` has index `n`. -/
theorem meanderIndex_single_single {n : ℕ} (hn : 0 < n) :
    (⟨Composition.single n hn, Composition.single n hn⟩ : Meander n).meanderIndex = n := by
  simpa [optSingleComp, hn] using single_optSingle_index n


end Papers.arxiv_2512_05890
