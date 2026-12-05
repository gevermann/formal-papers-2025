module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Baguley, Andreas Göbel, Nicolas
   Klodt, George Skretas, John Sylvester, Viktor Zamaraev, "Temporal Exploration of Random
   Spanning Tree Models", arXiv:2508.03361 (v1), https://arxiv.org/abs/2508.03361. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03361.TemporalDFS
import PaperLib.Probability.Concentration.GeometricSumTail
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2508_03361.LinkingBall
import Papers.arxiv_2508_03361.MinSpanningTree
import Papers.arxiv_2508_03361.StableDiffuse

/-!
# General $O(n^{3/2})$ Exploration Upper Bound for Random Spanning Tree Models

Formalization of Theorem `th:sqrt-close-vertices` (every vertex in an $n$-vertex Random Spanning
Tree model has at least $\sqrt{n}$ vertices that are $(700\sqrt{n}, 1/9)$-close to it) and Theorem
`thm:general-upper` (every $n$-vertex Random Spanning Tree model can be explored in $O(n^{3/2})$
snapshots with probability at least $1 - e^{-n}$) of Baguley, Göbel, Klodt, Skretas, Sylvester,
and Zamaraev, *Temporal Exploration of Random Spanning Tree Models* (`arXiv:2508.03361v1`), proven
under standard Lean axioms.

## Main declarations

- `sqrt_close_vertices_of_card`, `sqrt_close_vertices`: every vertex in a large $n$-vertex RST
  model has at least $\sqrt{n}$ vertices that are $(\lfloor 700\sqrt{n}\rfloor, 1/9)$-close to it
  (`th:sqrt-close-vertices`).
- `metaGraph`, `closeFinset_subset_connectedComponent_metaGraph`,
  `sqrt_le_card_connectedComponent_supp_metaGraph`, `card_connectedComponent_metaGraph_le_sqrt`:
  the closeness meta-graph on $V$ and its component size ($\ge \sqrt{n}$) and component count
  ($\le \sqrt{n}$) bounds.
- `general_exploration_upper_bound_natCast_of_card`, `general_exploration_upper_bound_natCast`,
  `general_exploration_upper_bound`: general $O(n^{3/2})$ exploration time upper bound holding with
  probability at least $1 - e^{-n}$ (`thm:general-upper`).

## Source correspondence

- Section 1.1 (`arXiv:2508.03361v1`, `main.tex` L133–139) & Section 3 (`main.tex` L434–445):
  `thm:general-upper`, meta-graph component traversal, and Janson geometric tail estimate.
- Section 3 (`arXiv:2508.03361v1`, `main.tex` L426–429) & Section 3.4 (`main.tex` L995–1054):
  `th:sqrt-close-vertices`, stopping-time linking slices, pairwise disjointness of escape sets, and
  expectation lower bound.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03361

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Papers.arxiv_2508_03361

/-! ### Prefix-shift independence helpers for `rstMeasure` -/

section PrefixShift

variable {V : Type*}

private def finPrefix (T : ℕ) (G : TemporalGraph V) : Fin T → SimpleGraph V := fun i ↦ G i.1

private def extFin (T : ℕ) (f : Fin T → SimpleGraph V) : TemporalGraph V :=
  fun s ↦ if h : s < T then f ⟨s, h⟩ else ⊥

private lemma extFin_finPrefix_eq (T : ℕ) (G : TemporalGraph V) {s : ℕ} (hs : s < T) :
    extFin T (finPrefix T G) s = G s := by simp [extFin, finPrefix, hs]

private lemma measurable_finPrefix (T : ℕ) : Measurable (finPrefix (V := V) T) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.1

private lemma rstMeasure_map_finPrefix (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (T : ℕ) : (rstMeasure μ).map (finPrefix T) = Measure.pi (fun _ : Fin T ↦ μ) := by
  rw [rstMeasure_def, ← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin T ↦ i.1) Fin.val_injective

private lemma rstMeasure_map_splitAt (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (T : ℕ) :
    (rstMeasure μ).map (fun G ↦ (finPrefix T G, shift G T)) =
      (Measure.pi (fun _ : Fin T ↦ μ)).prod (rstMeasure μ) := by
  let κ : Fin 2 → Type | ⟨0, _⟩ => Fin T | ⟨1, _⟩ => ℕ
  let e : (Σ i : Fin 2, κ i) ≃ ℕ :=
    { toFun := fun | ⟨⟨0, _⟩, j⟩ => j.1 | ⟨⟨1, _⟩, k⟩ => T + k
      invFun := fun n ↦ if h : n < T then ⟨⟨0, by decide⟩, ⟨n, h⟩⟩ else ⟨⟨1, by decide⟩, n - T⟩
      left_inv := fun
        | ⟨⟨0, _⟩, j⟩ => by simp [j.2]
        | ⟨⟨1, _⟩, k⟩ => by simp [show ¬ (T + k < T) by omega]
      right_inv := fun n ↦ by by_cases h : n < T <;> simp [h]; omega }
  let e₁ := (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ SimpleGraph V) e).symm
  let e₂ := MeasurableEquiv.piCurry (fun (i : Fin 2) (_ : κ i) ↦ SimpleGraph V)
  let e₃ := MeasurableEquiv.piFinTwo (fun i : Fin 2 ↦ κ i → SimpleGraph V)
  have h1 : (rstMeasure μ).map e₁ = Measure.infinitePi (fun _ : Σ i : Fin 2, κ i ↦ μ) := by
    rw [rstMeasure_def]
    exact ((MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq _).mp
      (Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ μ) e)).symm
  have h2 : (Measure.infinitePi (fun _ : Σ i : Fin 2, κ i ↦ μ)).map e₂ =
      Measure.pi (fun i : Fin 2 ↦ Measure.infinitePi (fun _ : κ i ↦ μ)) := by
    rw [Measure.infinitePi_map_piCurry (fun (i : Fin 2) (_ : κ i) ↦ μ), Measure.infinitePi_eq_pi]
  have h3 : (Measure.pi (fun i : Fin 2 ↦ Measure.infinitePi (fun _ : κ i ↦ μ))).map e₃ =
      (Measure.pi fun _ : Fin T ↦ μ).prod (rstMeasure μ) := by
    rw [(measurePreserving_piFinTwo _).map_eq, rstMeasure_def, Measure.infinitePi_eq_pi]
  rw [show (fun G : TemporalGraph V ↦ (finPrefix T G, shift G T)) = e₃ ∘ e₂ ∘ e₁ from rfl,
    ← Measure.map_map e₃.measurable (e₂.measurable.comp e₁.measurable),
    ← Measure.map_map e₂.measurable e₁.measurable, h1, h2, h3]

private lemma probReal_le_one_of_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Set Ω) : P.real S ≤ 1 :=
  (measureReal_mono (Set.subset_univ S)).trans probReal_univ.le

private lemma measureReal_shift_preimage (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (k : ℕ) {F : Set (TemporalGraph V)} (hF : MeasurableSet F) :
    (rstMeasure μ).real ((fun G ↦ shift G k) ⁻¹' F) = (rstMeasure μ).real F := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply (measurable_shift k) hF,
    rstMeasure_map_shift]

private lemma measureReal_prefix_inter_shift [Finite V] (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (T : ℕ) {E F : Set (TemporalGraph V)}
    (hE : ∀ G₁ G₂ : TemporalGraph V, (∀ i < T, G₁ i = G₂ i) → (G₁ ∈ E ↔ G₂ ∈ E))
    (hF : MeasurableSet F) :
    (rstMeasure μ).real (E ∩ (fun G ↦ shift G T) ⁻¹' F) =
      (rstMeasure μ).real E * (rstMeasure μ).real F := by
  let E_fin : Set (Fin T → SimpleGraph V) := {x | extFin T x ∈ E}
  have hE_pre : E = finPrefix T ⁻¹' E_fin := by
    ext G; exact hE G _ fun i hi ↦ (extFin_finPrefix_eq T G hi).symm
  have hpair : E ∩ (fun G ↦ shift G T) ⁻¹' F =
      (fun G ↦ (finPrefix T G, shift G T)) ⁻¹' (E_fin ×ˢ F) := by ext G; simp [hE_pre]
  have hmeas_split : Measurable (fun G : TemporalGraph V ↦ (finPrefix T G, shift G T)) :=
    (measurable_finPrefix T).prodMk (measurable_shift T)
  have h1 : rstMeasure μ (E ∩ (fun G ↦ shift G T) ⁻¹' F) =
      (Measure.pi fun _ : Fin T ↦ μ) E_fin * rstMeasure μ F := by
    rw [hpair, ← Measure.map_apply hmeas_split (MeasurableSet.of_discrete.prod hF),
      rstMeasure_map_splitAt, Measure.prod_prod]
  have h2 : (Measure.pi fun _ : Fin T ↦ μ) E_fin = rstMeasure μ E := by
    rw [hE_pre, ← rstMeasure_map_finPrefix μ T,
      Measure.map_apply (measurable_finPrefix T) MeasurableSet.of_discrete]
  rw [measureReal_def, h1, h2, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma integral_prefix_ite_shift [Finite V] (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (T : ℕ) (P : TemporalGraph V → Prop) [DecidablePred P]
    (hP : ∀ G₁ G₂ : TemporalGraph V, (∀ i < T, G₁ i = G₂ i) → (P G₁ ↔ P G₂))
    {f : TemporalGraph V → ℝ} (hf : Integrable f (rstMeasure μ)) :
    ∫ G, (if P G then f (shift G T) else 0) ∂(rstMeasure μ) =
      (rstMeasure μ).real {G | P G} * ∫ H, f H ∂(rstMeasure μ) := by
  have : Finite (SimpleGraph V) :=
    Finite.of_injective SimpleGraph.edgeSet SimpleGraph.edgeSet_injective
  let E_fin : Set (Fin T → SimpleGraph V) := {x | P (extFin T x)}
  let g₁ : (Fin T → SimpleGraph V) → ℝ := E_fin.indicator 1
  let g : (Fin T → SimpleGraph V) × TemporalGraph V → ℝ := fun p ↦ g₁ p.1 * f p.2
  have hfun : (fun G : TemporalGraph V ↦ if P G then f (shift G T) else 0) =
      fun G ↦ g (finPrefix T G, shift G T) := by
    funext G
    have hiff : P G ↔ finPrefix T G ∈ E_fin :=
      hP G _ fun i hi ↦ (extFin_finPrefix_eq T G hi).symm
    by_cases h : P G
    · simp [g, g₁, h, Set.indicator_of_mem (hiff.mp h)]
    · have hm : finPrefix T G ∉ E_fin := fun hm ↦ h (hiff.mpr hm)
      simp [g, g₁, h, Set.indicator_of_notMem hm]
  rw [hfun]
  have hmeas_split : Measurable (fun G : TemporalGraph V ↦ (finPrefix T G, shift G T)) :=
    (measurable_finPrefix T).prodMk (measurable_shift T)
  have hg_int : Integrable g ((Measure.pi fun _ : Fin T ↦ μ).prod (rstMeasure μ)) :=
    Integrable.mul_prod (Integrable.of_finite (μ := Measure.pi fun _ : Fin T ↦ μ)) hf
  have hmap := integral_map (μ := rstMeasure μ) (f := g) hmeas_split.aemeasurable (by
    rw [rstMeasure_map_splitAt μ T]; exact hg_int.aestronglyMeasurable)
  rw [rstMeasure_map_splitAt μ T] at hmap
  rw [← hmap, integral_prod_mul]
  congr 1
  dsimp only [g₁]
  rw [integral_indicator_one MeasurableSet.of_discrete]
  have hpre : {G : TemporalGraph V | P G} = finPrefix T ⁻¹' E_fin := by
    ext G; exact hP G _ fun i hi ↦ (extFin_finPrefix_eq T G hi).symm
  rw [hpre, measureReal_def, measureReal_def, ← rstMeasure_map_finPrefix μ T,
    Measure.map_apply (measurable_finPrefix T) MeasurableSet.of_discrete]

end PrefixShift

/-! ### Stopping-time linking slices and Theorem `th:sqrt-close-vertices` -/

section SqrtCloseVertices

section LinkingSlices

variable {V : Type*}

/-- Event that snapshot `s` is the `(r + 1)`-th (`0`-indexed `r`-th) `(B, C)`-linking snapshot
of `G`. -/
private def isNthLink (B C : Finset V) (r s : ℕ) (G : TemporalGraph V) : Prop :=
  (linkingSnapshots B C G s).card = r ∧ IsLinking B C (G s)

private lemma isNthLink_congr (B C : Finset V) (r s : ℕ) {G₁ G₂ : TemporalGraph V}
    (h : ∀ i < s + 1, G₁ i = G₂ i) : isNthLink B C r s G₁ ↔ isNthLink B C r s G₂ := by
  have hsnap : linkingSnapshots B C G₁ s = linkingSnapshots B C G₂ s := by
    ext i; simp only [mem_linkingSnapshots_iff]
    exact and_congr_right fun hi ↦ by rw [h i (Nat.lt_succ_of_lt hi)]
  simp only [isNthLink, hsnap, h s (Nat.lt_succ_self s)]

private lemma linkingSnapshots_mono (B C : Finset V) (G : TemporalGraph V) {s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂) : linkingSnapshots B C G s₁ ⊆ linkingSnapshots B C G s₂ :=
  fun _ hi ↦ (mem_linkingSnapshots_iff ..).mpr
    ⟨lt_of_lt_of_le ((mem_linkingSnapshots_iff ..).mp hi).1 h,
      ((mem_linkingSnapshots_iff ..).mp hi).2⟩

private lemma card_linkingSnapshots_succ_of_isLinking (B C : Finset V) (G : TemporalGraph V)
    (s : ℕ) (hs : IsLinking B C (G s)) :
    (linkingSnapshots B C G (s + 1)).card = (linkingSnapshots B C G s).card + 1 := by
  have hins : linkingSnapshots B C G (s + 1) = insert s (linkingSnapshots B C G s) := by
    ext i; simp only [mem_linkingSnapshots_iff, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, hlink⟩
      exact (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h' ↦ Or.inr ⟨h', hlink⟩) Or.inl
    · rintro (rfl | ⟨hlt, hlink⟩)
      · exact ⟨Nat.lt_succ_self i, hs⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, hlink⟩
  rw [hins, Finset.card_insert_of_notMem (by simp [mem_linkingSnapshots_iff])]

private lemma card_linkingSnapshots_succ_of_not_isLinking (B C : Finset V) (G : TemporalGraph V)
    (s : ℕ) (hs : ¬ IsLinking B C (G s)) :
    (linkingSnapshots B C G (s + 1)).card = (linkingSnapshots B C G s).card := by
  congr 1; ext i; simp only [mem_linkingSnapshots_iff]
  refine ⟨fun ⟨hlt, hlink⟩ ↦ ⟨?_, hlink⟩, fun ⟨hlt, hlink⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hlink⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | rfl
  · exact h'
  · exact absurd hlink hs

private lemma isNthLink_lt_of_lt {B C : Finset V} {r₁ r₂ s₁ s₂ : ℕ} {G : TemporalGraph V}
    (hr : r₁ < r₂) (h₁ : isNthLink B C r₁ s₁ G) (h₂ : isNthLink B C r₂ s₂ G) : s₁ < s₂ := by
  by_contra hnot
  rcases eq_or_lt_of_le (Nat.not_lt.mp hnot) with rfl | hlt
  · have : r₁ = r₂ := h₁.1.symm.trans h₂.1; omega
  · have h1 := card_linkingSnapshots_succ_of_isLinking B C G s₂ h₂.2
    have h2 := Finset.card_le_card (linkingSnapshots_mono B C G (Nat.succ_le_of_lt hlt))
    rw [h₂.1] at h1; rw [h1, h₁.1] at h2; omega

private lemma isNthLink_unique {B C : Finset V} {r s₁ s₂ : ℕ} {G : TemporalGraph V}
    (h₁ : isNthLink B C r s₁ G) (h₂ : isNthLink B C r s₂ G) : s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
  · have h1 := card_linkingSnapshots_succ_of_isLinking B C G s₁ h₁.2
    have h2 := Finset.card_le_card (linkingSnapshots_mono B C G (Nat.succ_le_of_lt hlt))
    rw [h₁.1] at h1; rw [h1, h₂.1] at h2; omega
  · exact heq
  · have h1 := card_linkingSnapshots_succ_of_isLinking B C G s₂ h₂.2
    have h2 := Finset.card_le_card (linkingSnapshots_mono B C G (Nat.succ_le_of_lt hgt))
    rw [h₂.1] at h1; rw [h1, h₁.1] at h2; omega

private lemma exists_isNthLink_iff (B C : Finset V) (r τ₁ : ℕ) (G : TemporalGraph V) :
    (∃ s < τ₁, isNthLink B C r s G) ↔ r < (linkingSnapshots B C G τ₁).card := by
  constructor
  · rintro ⟨s, hs, hnth⟩
    have h1 := card_linkingSnapshots_succ_of_isLinking B C G s hnth.2
    have h2 := Finset.card_le_card (linkingSnapshots_mono B C G (Nat.succ_le_of_lt hs))
    rw [hnth.1] at h1; rw [h1] at h2; omega
  · induction τ₁ with
    | zero =>
      have hempty : linkingSnapshots B C G 0 = ∅ := by ext i; simp [mem_linkingSnapshots_iff]
      simp [hempty]
    | succ m ih =>
      intro hlt
      by_cases hlt_m : r < (linkingSnapshots B C G m).card
      · rcases ih hlt_m with ⟨s, hs, hnth⟩
        exact ⟨s, Nat.lt_succ_of_lt hs, hnth⟩
      · by_cases hm : IsLinking B C (G m)
        · have hsucc := card_linkingSnapshots_succ_of_isLinking B C G m hm
          exact ⟨m, Nat.lt_succ_self m, by omega, hm⟩
        · have hsucc := card_linkingSnapshots_succ_of_not_isLinking B C G m hm
          omega

variable [LinearOrder V]

/-- Deterministic choice of a vertex in `C` linked to `B` in snapshot `F` (defaulting to `v₀`). -/
private noncomputable def linkRep (B C : Finset V) (v₀ : V) (F : SimpleGraph V) : V := by
  classical
  let S := C.filter (fun u ↦ ∃ b ∈ B, F.Adj b u)
  exact if h : S.Nonempty then S.min' h else v₀

private lemma linkRep_spec {B C : Finset V} {v₀ : V} {F : SimpleGraph V}
    (hlink : IsLinking B C F) :
    linkRep B C v₀ F ∈ C ∧ ∃ b ∈ B, F.Adj b (linkRep B C v₀ F) := by
  classical
  rw [isLinking_iff] at hlink
  rcases hlink with ⟨b₀, hb₀, u₀, hu₀, hadj₀⟩
  let S := C.filter (fun u ↦ ∃ b ∈ B, F.Adj b u)
  have hne : S.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, b₀, hb₀, hadj₀⟩⟩
  have hmem : linkRep B C v₀ F ∈ S := by
    simp only [linkRep, S, hne, ↓reduceDIte]
    exact Finset.min'_mem S hne
  exact Finset.mem_filter.mp hmem

variable [Fintype V]

private noncomputable def escapeSlice (B C : Finset V) (v₀ : V) (τ₁ τ₂ s : ℕ)
    (G : TemporalGraph V) : Finset V :=
  temporalDFS (shift G (s + 1)) (linkRep B C v₀ (G s)) (τ₁ + τ₂ - (s + 1)) \
    reachableFinset (shift G (s + 1)) (τ₁ + τ₂ - (s + 1)) B

private noncomputable def escapeSetAt (B C : Finset V) (v₀ : V) (τ₁ τ₂ r : ℕ)
    (G : TemporalGraph V) : Finset V := by
  classical
  exact ((Finset.range τ₁).filter (fun s ↦ isNthLink B C r s G)).biUnion
    (fun s ↦ escapeSlice B C v₀ τ₁ τ₂ s G)

private lemma card_escapeSetAt_eq (B C : Finset V) (v₀ : V) (τ₁ τ₂ r : ℕ)
    (G : TemporalGraph V) [DecidablePred (fun s ↦ isNthLink B C r s G)] :
    ((escapeSetAt B C v₀ τ₁ τ₂ r G).card : ℝ) =
      ∑ s ∈ Finset.range τ₁, ∑ u ∈ C,
        if isNthLink B C r s G ∧ linkRep B C v₀ (G s) = u then
          ((temporalDFS (shift G (s + 1)) u (τ₁ + τ₂ - (s + 1)) \
            reachableFinset (shift G (s + 1)) (τ₁ + τ₂ - (s + 1)) B).card : ℝ)
        else 0 := by
  have hbi : (escapeSetAt B C v₀ τ₁ τ₂ r G).card =
      ∑ s ∈ (Finset.range τ₁).filter (fun s ↦ isNthLink B C r s G),
        (escapeSlice B C v₀ τ₁ τ₂ s G).card := by
    dsimp only [escapeSetAt]
    rw [Finset.filter_congr_decidable (Finset.range τ₁) (fun s ↦ isNthLink B C r s G)]
    refine Finset.card_biUnion fun s₁ hs₁ s₂ hs₂ hne ↦ ?_
    exact absurd (isNthLink_unique (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2) hne
  rw [hbi, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : isNthLink B C r s G
  · have huC : linkRep B C v₀ (G s) ∈ C := (linkRep_spec hs.2).1
    simp only [hs, true_and, ↓reduceIte]
    rw [Finset.sum_eq_single (linkRep B C v₀ (G s))]
    · simp [escapeSlice]
    · intro u _ hne; simp [hne.symm]
    · intro hnot; exact absurd huC hnot
  · simp [hs]

private lemma disjoint_escapeSetAt {B C : Finset V} (v₀ : V) (τ₁ τ₂ : ℕ)
    {G : TemporalGraph V} (hG : AlwaysConnected G) {r₁ r₂ : ℕ} (hr : r₁ < r₂) :
    Disjoint (escapeSetAt B C v₀ τ₁ τ₂ r₁ G) (escapeSetAt B C v₀ τ₁ τ₂ r₂ G) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  dsimp only [escapeSetAt] at hx₁ hx₂
  rcases Finset.mem_biUnion.mp hx₁ with ⟨s₁, hs₁, hx_s₁⟩
  rcases Finset.mem_biUnion.mp hx₂ with ⟨s₂, hs₂, hx_s₂⟩
  rcases Finset.mem_filter.mp hs₁ with ⟨hs₁_lt, hnth₁⟩
  rcases Finset.mem_filter.mp hs₂ with ⟨hs₂_lt, hnth₂⟩
  rw [Finset.mem_range] at hs₁_lt hs₂_lt
  have hlt_s : s₁ < s₂ := isNthLink_lt_of_lt hr hnth₁ hnth₂
  rcases (linkRep_spec hnth₂.2).2 with ⟨b₂, hb₂, hadj₂⟩
  have hreach₂ : ReachableIn (shift G (s₂ + 1)) (τ₁ + τ₂ - (s₂ + 1))
      (linkRep B C v₀ (G s₂)) x :=
    mem_temporalDFS_reachableIn (fun i _ ↦ (hG.shift (s₂ + 1)) i) (Finset.mem_sdiff.mp hx_s₂).1
  have hstep_b₂ : ReachableIn (shift G (s₁ + 1)) (s₂ - s₁) b₂ (linkRep B C v₀ (G s₂)) := by
    refine ⟨TemporalWalk.single (T := s₂ - s₁) (t := s₂ - (s₁ + 1)) (by omega) ?_⟩
    simpa [shift_apply, show s₁ + 1 + (s₂ - (s₁ + 1)) = s₂ by omega] using hadj₂
  have hshift_eq : shift (shift G (s₁ + 1)) (s₂ - s₁) = shift G (s₂ + 1) := by
    rw [shift_shift, show s₁ + 1 + (s₂ - s₁) = s₂ + 1 by omega]
  have hconcat : ReachableIn (shift G (s₁ + 1)) (τ₁ + τ₂ - (s₁ + 1)) b₂ x := by
    rw [show τ₁ + τ₂ - (s₁ + 1) = (s₂ - s₁) + (τ₁ + τ₂ - (s₂ + 1)) by omega]
    exact hstep_b₂.trans_shift (hshift_eq.symm ▸ hreach₂)
  exact (Finset.mem_sdiff.mp hx_s₁).2
    ((mem_reachableFinset_iff ..).mpr ⟨b₂, Finset.mem_coe.mpr hb₂, hconcat⟩)

private lemma sum_card_escapeSetAt_le (B C : Finset V) (v₀ : V) (τ₁ τ₂ ℓ : ℕ)
    {G : TemporalGraph V} (hG : AlwaysConnected G) :
    ∑ r ∈ Finset.range ℓ, (escapeSetAt B C v₀ τ₁ τ₂ r G).card ≤ Fintype.card V := by
  classical
  have hpw : (Finset.range ℓ : Set ℕ).PairwiseDisjoint (fun r ↦ escapeSetAt B C v₀ τ₁ τ₂ r G) := by
    intro r₁ _ r₂ _ hne
    exact (lt_or_gt_of_ne hne).elim (disjoint_escapeSetAt v₀ τ₁ τ₂ hG)
      fun hgt ↦ (disjoint_escapeSetAt v₀ τ₁ τ₂ hG hgt).symm
  rw [← Finset.card_biUnion hpw]
  exact Finset.card_le_univ _

private lemma measurable_card_escapeSetAt (B C : Finset V) (v₀ : V) (τ₁ τ₂ r : ℕ) :
    Measurable (fun G : TemporalGraph V ↦ ((escapeSetAt B C v₀ τ₁ τ₂ r G).card : ℝ)) := by
  classical
  refine measurable_of_prefix (τ₁ + τ₂) fun G₁ G₂ h ↦ ?_
  suffices escapeSetAt B C v₀ τ₁ τ₂ r G₁ = escapeSetAt B C v₀ τ₁ τ₂ r G₂ by rw [this]
  dsimp only [escapeSetAt]
  have hflt : (Finset.range τ₁).filter (fun s ↦ isNthLink B C r s G₁) =
      (Finset.range τ₁).filter (fun s ↦ isNthLink B C r s G₂) :=
    Finset.filter_congr fun s hs ↦ by
      have hs_lt : s < τ₁ := Finset.mem_range.mp hs
      exact isNthLink_congr B C r s fun i hi ↦ h i (by omega)
  rw [hflt]
  refine Finset.biUnion_congr rfl fun s hs ↦ ?_
  have hs_lt : s < τ₁ := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
  dsimp only [escapeSlice]
  rw [h s (by omega),
    temporalDFS_congr (G₁ := shift G₁ (s + 1)) (G₂ := shift G₂ (s + 1)) _
      (fun i hi ↦ by simp only [shift_apply]; exact h _ (by omega)),
    reachableFinset_congr (G₁ := shift G₁ (s + 1)) (G₂ := shift G₂ (s + 1))
      (fun i hi ↦ by simp only [shift_apply]; exact h _ (by omega))]

end LinkingSlices

/-- **Theorem `th:sqrt-close-vertices`** (general finite vertex set formulation): in any Random
Spanning Tree model on a finite vertex set `V` of cardinality `|V| ≥ 10 ^ 6`, every vertex `v` has
at least `√|V|` vertices that are `(⌊700 * √|V|⌋₊, 1 / 9)`-close to `v`. -/
theorem sqrt_close_vertices_of_card {V : Type*} [Fintype V] [LinearOrder V]
    (hn : 10 ^ 6 ≤ Fintype.card V) {T : Set (SimpleGraph V)} (hT : ∀ F ∈ T, F.IsTree)
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (hμ : μ Tᶜ = 0) (v : V) :
    Real.sqrt (Fintype.card V) ≤
      ((closeFinset μ ⌊700 * Real.sqrt (Fintype.card V)⌋₊ (1 / 9) v).card : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  have hn_real : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ge : (1000 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
  set k : ℕ := ⌊Real.sqrt n⌋₊
  have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt n := Nat.floor_le (Real.sqrt_nonneg n)
  have hsqrt_lt_k1 : Real.sqrt n < (k : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt n)
  have hk_ge : 1000 ≤ k := Nat.le_floor hsqrt_ge
  have hk_real_ge : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hk_lt_n : k < n := by
    have hk_sq : (k : ℝ) * (k : ℝ) ≤ (n : ℝ) :=
      (mul_self_le_mul_self (Nat.cast_nonneg k) hk_le_sqrt).trans_eq
        (Real.mul_self_sqrt (Nat.cast_nonneg n))
    have hnat_sq : k * k ≤ n := by exact_mod_cast hk_sq
    nlinarith
  set t : ℕ := 22 * k
  set τ₁ : ℕ := 100 * k
  set τ₂ : ℕ := 100 * k
  set T_hor : ℕ := 3 * (τ₁ + τ₂) + 4 * t
  have hT_hor_le : T_hor ≤ ⌊700 * Real.sqrt n⌋₊ := by
    apply Nat.le_floor
    have hEq : (T_hor : ℝ) = 688 * (k : ℝ) := by
      rw [show T_hor = 688 * k by omega]; push_cast; ring
    linarith
  by_contra hlt_close
  push Not at hlt_close
  have hsub_close : closeFinset μ T_hor (1 / 9) v ⊆
      closeFinset μ ⌊700 * Real.sqrt n⌋₊ (1 / 9) v := fun w hw ↦
    (mem_closeFinset_iff ..).mpr (isClose_mono_time hT_hor_le ((mem_closeFinset_iff ..).mp hw))
  have hcard_close_lt : ((closeFinset μ T_hor (1 / 9) v).card : ℝ) < Real.sqrt n :=
    lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hsub_close) hlt_close
  have hcard_close_le : (closeFinset μ T_hor (1 / 9) v).card ≤ k :=
    Nat.le_floor hcard_close_lt.le
  have hconn : μ {F | F.Connected}ᶜ = 0 := measure_connected_compl_eq_zero_of_isTree hT hμ
  set B : Finset V := dfsBall μ t (1 / 9) v
  set C : Finset V := farFinset μ T_hor (1 / 9) v
  have hexp_ge : ∀ r : ℕ,
      ((τ₂ : ℝ) / 300) * (rstMeasure μ).real {G | r < (linkingSnapshots B C G τ₁).card} ≤
        ∫ G, ((escapeSetAt B C v τ₁ τ₂ r G).card : ℝ) ∂(rstMeasure μ) := by
    intro r
    have hterm_int : ∀ s ∈ Finset.range τ₁, ∀ u ∈ C,
        Integrable (fun G : TemporalGraph V ↦
          if isNthLink B C r s G ∧ linkRep B C v (G s) = u then
            ((temporalDFS (shift G (s + 1)) u (τ₁ + τ₂ - (s + 1)) \
              reachableFinset (shift G (s + 1)) (τ₁ + τ₂ - (s + 1)) B).card : ℝ)
          else 0) (rstMeasure μ) := by
      intro s hs u _
      have hs_lt : s < τ₁ := Finset.mem_range.mp hs
      refine Integrable.of_bound
        (measurable_of_prefix (τ₁ + τ₂) fun G₁ G₂ h ↦ ?_).aestronglyMeasurable
        (n : ℝ) (Filter.Eventually.of_forall fun G ↦ ?_)
      · have hnth := isNthLink_congr B C r s (G₁ := G₁) (G₂ := G₂) fun i hi ↦ h i (by omega)
        have hrep : linkRep B C v (G₁ s) = linkRep B C v (G₂ s) := by rw [h s (by omega)]
        have hdfs := temporalDFS_congr (G₁ := shift G₁ (s + 1)) (G₂ := shift G₂ (s + 1)) u
          (t := τ₁ + τ₂ - (s + 1)) fun i hi ↦ by simp only [shift_apply]; exact h _ (by omega)
        have hrf := reachableFinset_congr (G₁ := shift G₁ (s + 1)) (G₂ := shift G₂ (s + 1))
          (T := τ₁ + τ₂ - (s + 1)) (fun i hi ↦ by simp only [shift_apply]; exact h _ (by omega)) B
        by_cases hc : isNthLink B C r s G₁ ∧ linkRep B C v (G₁ s) = u
        · simp [hc, show isNthLink B C r s G₂ ∧ linkRep B C v (G₂ s) = u from
            ⟨hnth.mp hc.1, hrep ▸ hc.2⟩, hdfs, hrf]
        · simp [hc, show ¬ (isNthLink B C r s G₂ ∧ linkRep B C v (G₂ s) = u) from
            fun h2 ↦ hc ⟨hnth.mpr h2.1, hrep.symm ▸ h2.2⟩]
      · split_ifs
        · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Finset.card_le_univ _
        · simp [Nat.cast_nonneg]
    have hint_eq : ∫ G, ((escapeSetAt B C v τ₁ τ₂ r G).card : ℝ) ∂(rstMeasure μ) =
        ∑ s ∈ Finset.range τ₁, ∑ u ∈ C,
          ∫ G, (if isNthLink B C r s G ∧ linkRep B C v (G s) = u then
            ((temporalDFS (shift G (s + 1)) u (τ₁ + τ₂ - (s + 1)) \
              reachableFinset (shift G (s + 1)) (τ₁ + τ₂ - (s + 1)) B).card : ℝ)
          else 0) ∂(rstMeasure μ) := by
      simp_rw [card_escapeSetAt_eq B C v τ₁ τ₂ r]
      rw [integral_finsetSum _ fun s hs ↦ integrable_finsetSum _ fun u hu ↦ hterm_int s hs u hu]
      exact Finset.sum_congr rfl fun s hs ↦ integral_finsetSum _ fun u hu ↦ hterm_int s hs u hu
    rw [hint_eq]
    have hslice_ge : ∀ s ∈ Finset.range τ₁, ∀ u ∈ C,
        ((τ₂ : ℝ) / 300) *
            (rstMeasure μ).real {G | isNthLink B C r s G ∧ linkRep B C v (G s) = u} ≤
          ∫ G, (if isNthLink B C r s G ∧ linkRep B C v (G s) = u then
            ((temporalDFS (shift G (s + 1)) u (τ₁ + τ₂ - (s + 1)) \
              reachableFinset (shift G (s + 1)) (τ₁ + τ₂ - (s + 1)) B).card : ℝ)
          else 0) ∂(rstMeasure μ) := by
      intro s hs u huC
      have hs_lt : s < τ₁ := Finset.mem_range.mp hs
      set T_s : ℕ := τ₁ + τ₂ - (s + 1)
      let f_s : TemporalGraph V → ℝ :=
        fun H ↦ ((temporalDFS H u T_s \ reachableFinset H T_s B).card : ℝ)
      have hf_int : Integrable f_s (rstMeasure μ) :=
        Integrable.of_bound
          (measurable_of_prefix T_s fun _ _ h ↦ by
            simp [f_s, temporalDFS_congr u h, reachableFinset_congr h]).aestronglyMeasurable
          (n : ℝ) (Filter.Eventually.of_forall fun _ ↦ by
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Finset.card_le_univ _)
      rw [integral_prefix_ite_shift μ (s + 1)
        (fun G ↦ isNthLink B C r s G ∧ linkRep B C v (G s) = u)
        (fun G₁ G₂ h ↦ and_congr (isNthLink_congr B C r s h) (by rw [h s (Nat.lt_succ_self s)]))
        hf_int]
      have hTs_ge : τ₂ ≤ T_s := by omega
      have hT_lo : 20 * Real.sqrt n ≤ (T_s : ℝ) := by
        have : (100 : ℝ) * (k : ℝ) ≤ (T_s : ℝ) := by exact_mod_cast hTs_ge
        linarith
      have hT_hi : (T_s : ℝ) ≤ (n : ℝ) / 2 := by
        have hTs_cast : (T_s : ℝ) ≤ 200 * (k : ℝ) := by
          exact_mod_cast (show T_s ≤ 200 * k by omega)
        have hmul_sqrt : 400 * Real.sqrt n ≤ (n : ℝ) :=
          (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg n)).trans_eq
            (Real.mul_self_sqrt (Nat.cast_nonneg n))
        linarith
      have hfar_uv : IsFar μ (3 * T_s + 4 * t) (1 / 9) u v :=
        isFar_anti_time (by omega : 3 * T_s + 4 * t ≤ T_hor)
          (isFar_symm ((mem_farFinset_iff μ T_hor (1 / 9) v u).mp huC))
      have hcor := expected_dfs_diff_reachable_dfsBall_ge μ hconn
        (by omega : 10000 ≤ Fintype.card V) (by norm_num : (0 : ℝ) < 1 / 9) le_rfl
        hT_lo hT_hi hfar_uv
      have hτ₂_le_Ts : (τ₂ : ℝ) / 300 ≤ (T_s : ℝ) / 300 := by
        have : (τ₂ : ℝ) ≤ (T_s : ℝ) := by exact_mod_cast hTs_ge
        linarith
      rw [mul_comm ((rstMeasure μ).real _)]
      exact mul_le_mul_of_nonneg_right (hτ₂_le_Ts.trans hcor) measureReal_nonneg
    have hprob_sum : ∑ s ∈ Finset.range τ₁, ∑ u ∈ C,
        (rstMeasure μ).real {G | isNthLink B C r s G ∧ linkRep B C v (G s) = u} =
        (rstMeasure μ).real {G | r < (linkingSnapshots B C G τ₁).card} := by
      have hinner : ∀ s ∈ Finset.range τ₁,
          ∑ u ∈ C, (rstMeasure μ).real {G | isNthLink B C r s G ∧ linkRep B C v (G s) = u} =
            (rstMeasure μ).real {G | isNthLink B C r s G} := fun s _ ↦ by
        have heq_set : {G : TemporalGraph V | isNthLink B C r s G} =
            ⋃ u ∈ C, {G | isNthLink B C r s G ∧ linkRep B C v (G s) = u} := by
          ext G; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
          exact ⟨fun h ↦ ⟨linkRep B C v (G s), (linkRep_spec h.2).1, h, rfl⟩,
            fun ⟨_, _, h, _⟩ ↦ h⟩
        rw [heq_set, measureReal_biUnion_finset]
        · intro u₁ _ u₂ _ hne; rw [Function.onFun, Set.disjoint_left]
          exact fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
        · exact fun _ _ ↦ measurableSet_of_prefix (s + 1) fun _ _ h ↦
            and_congr (isNthLink_congr B C r s h) (by rw [h s (Nat.lt_succ_self s)])
      rw [Finset.sum_congr rfl hinner]
      have houter : {G : TemporalGraph V | r < (linkingSnapshots B C G τ₁).card} =
          ⋃ s ∈ Finset.range τ₁, {G | isNthLink B C r s G} := by
        ext G; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
        exact (exists_isNthLink_iff B C r τ₁ G).symm
      rw [houter, measureReal_biUnion_finset]
      · intro s₁ _ s₂ _ hne; rw [Function.onFun, Set.disjoint_left]
        exact fun _ h₁ h₂ ↦ hne (isNthLink_unique h₁ h₂)
      · exact fun s _ ↦ measurableSet_of_prefix (s + 1) fun _ _ h ↦ isNthLink_congr B C r s h
    calc ((τ₂ : ℝ) / 300) * (rstMeasure μ).real {G | r < (linkingSnapshots B C G τ₁).card}
        = ∑ s ∈ Finset.range τ₁, ∑ u ∈ C,
            ((τ₂ : ℝ) / 300) *
              (rstMeasure μ).real {G | isNthLink B C r s G ∧ linkRep B C v (G s) = u} := by
          rw [← hprob_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun u hu ↦ hslice_ge s hs u hu
  set ℓ : ℕ := ⌈9 * (τ₁ : ℝ) / 220⌉₊
  have hmany := prob_many_linkingSnapshots_ge hconn (le_rfl : (1 / 9 : ℝ) ≤ 1 / 9) hk_lt_n
    (by omega : 22 * k ≤ T_hor) v hcard_close_le τ₁
  have hr_prob_ge : ∀ r ∈ Finset.range ℓ,
      1 - Real.exp (-(τ₁ : ℝ) / 4400) ≤
        (rstMeasure μ).real {G | r < (linkingSnapshots B C G τ₁).card} := fun r hr ↦
    hmany.trans (measureReal_mono fun G hG ↦
      lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.ceil_le.mpr hG))
  have hsum_int_le :
      ∑ r ∈ Finset.range ℓ, ∫ G, ((escapeSetAt B C v τ₁ τ₂ r G).card : ℝ) ∂(rstMeasure μ) ≤
        (n : ℝ) := by
    have hint_r : ∀ r ∈ Finset.range ℓ,
        Integrable (fun G : TemporalGraph V ↦ ((escapeSetAt B C v τ₁ τ₂ r G).card : ℝ))
          (rstMeasure μ) := fun r _ ↦
      Integrable.of_bound (measurable_card_escapeSetAt B C v τ₁ τ₂ r).aestronglyMeasurable
        (n : ℝ) (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Finset.card_le_univ _)
    rw [← integral_finsetSum _ hint_r]
    have hae : ∀ᵐ G ∂(rstMeasure μ),
        ∑ r ∈ Finset.range ℓ, ((escapeSetAt B C v τ₁ τ₂ r G).card : ℝ) ≤ (n : ℝ) := by
      filter_upwards [rstMeasure_ae_alwaysConnected hT μ hμ] with G hG
      rw [← Nat.cast_sum]
      exact_mod_cast sum_card_escapeSetAt_le B C v τ₁ τ₂ ℓ hG
    exact (integral_mono_ae (integrable_finsetSum _ hint_r) (integrable_const _) hae).trans_eq
      (by simp)
  have hexp_small : Real.exp (-(τ₁ : ℝ) / 4400) ≤ 1 / 21 := by
    have hτ₁_ge : (20 : ℝ) ≤ (τ₁ : ℝ) / 4400 := by
      have : (τ₁ : ℝ) = 100 * (k : ℝ) := by simp [τ₁]
      linarith
    have h1 : (21 : ℝ) ≤ Real.exp ((τ₁ : ℝ) / 4400) := by
      linarith [Real.add_one_le_exp ((τ₁ : ℝ) / 4400)]
    rw [show -(τ₁ : ℝ) / 4400 = -((τ₁ : ℝ) / 4400) by ring, Real.exp_neg]
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 21) h1
  have hℓ_ge : 45 * (k : ℝ) / 11 ≤ (ℓ : ℝ) := by
    have h1 : 9 * (τ₁ : ℝ) / 220 ≤ (ℓ : ℝ) := Nat.le_ceil _
    have h2 : (τ₁ : ℝ) = 100 * (k : ℝ) := by simp [τ₁]
    linarith
  have hτ₂_eq : (τ₂ : ℝ) / 300 = (k : ℝ) / 3 := by
    have : (τ₂ : ℝ) = 100 * (k : ℝ) := by simp [τ₂]
    linarith
  have hsum_int_ge :
      (ℓ : ℝ) * ((τ₂ : ℝ) / 300) * (1 - Real.exp (-(τ₁ : ℝ) / 4400)) ≤
        ∑ r ∈ Finset.range ℓ, ∫ G, ((escapeSetAt B C v τ₁ τ₂ r G).card : ℝ) ∂(rstMeasure μ) := by
    calc (ℓ : ℝ) * ((τ₂ : ℝ) / 300) * (1 - Real.exp (-(τ₁ : ℝ) / 4400))
        = ∑ _r ∈ Finset.range ℓ,
            ((τ₂ : ℝ) / 300) * (1 - Real.exp (-(τ₁ : ℝ) / 4400)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ r ∈ Finset.range ℓ,
            ((τ₂ : ℝ) / 300) * (rstMeasure μ).real {G | r < (linkingSnapshots B C G τ₁).card} :=
          Finset.sum_le_sum fun r hr ↦
            mul_le_mul_of_nonneg_left (hr_prob_ge r hr) (by positivity)
      _ ≤ _ := Finset.sum_le_sum fun r _ ↦ hexp_ge r
  have hn_lt_k1 : (n : ℝ) < ((k : ℝ) + 1) ^ 2 := by
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg n) hsqrt_lt_k1
    rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hsq
    linarith
  have hprod1 : (15 / 11 : ℝ) * (k : ℝ) ^ 2 ≤ (ℓ : ℝ) * ((τ₂ : ℝ) / 300) := by
    rw [hτ₂_eq]; nlinarith
  have hlow_prod : (100 / 77 : ℝ) * (k : ℝ) ^ 2 ≤
      (ℓ : ℝ) * ((τ₂ : ℝ) / 300) * (1 - Real.exp (-(τ₁ : ℝ) / 4400)) := by
    calc (100 / 77 : ℝ) * (k : ℝ) ^ 2
        = ((15 / 11 : ℝ) * (k : ℝ) ^ 2) * (20 / 21 : ℝ) := by ring
      _ ≤ ((ℓ : ℝ) * ((τ₂ : ℝ) / 300)) * (1 - Real.exp (-(τ₁ : ℝ) / 4400)) :=
          mul_le_mul hprod1 (by linarith) (by norm_num) (by positivity)
  nlinarith

/-- **Theorem `th:sqrt-close-vertices`**: for sufficiently large `n`, in any Random Spanning Tree
model `(T, μ)` on `Fin n`, every vertex `v` has at least `√n` vertices that are
`(⌊700 * √n⌋₊, 1 / 9)`-close to `v`. -/
theorem sqrt_close_vertices :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ (T : Set (SimpleGraph (Fin n))), (∀ F ∈ T, F.IsTree) →
        ∀ (μ : Measure (SimpleGraph (Fin n))) [IsProbabilityMeasure μ], μ Tᶜ = 0 →
          ∀ v : Fin n,
            Real.sqrt n ≤ ((closeFinset μ ⌊700 * Real.sqrt n⌋₊ (1 / 9) v).card : ℝ) :=
  ⟨10 ^ 6, fun n hn T hT μ _ hμ v ↦ by
    simpa only [Fintype.card_fin] using
      sqrt_close_vertices_of_card (V := Fin n) (by simpa using hn) hT μ hμ v⟩

end SqrtCloseVertices

/-! ### Closeness meta-graph and connected component bounds -/

section MetaGraph

/-- The `(t, p)`-closeness meta-graph on vertex set `V`: distinct vertices `u` and `w` are
adjacent iff they are `(t, p)`-close under snapshot distribution `μ`. -/
def metaGraph {V : Type*} (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (t : ℕ) (p : ℝ) : SimpleGraph V where
  Adj u w := u ≠ w ∧ IsClose μ t p u w
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, isClose_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem metaGraph_def {V : Type*} (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (t : ℕ) (p : ℝ) :
    metaGraph μ t p =
      { Adj := fun u w ↦ u ≠ w ∧ IsClose μ t p u w
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, isClose_symm h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rw [metaGraph]

@[simp]
theorem metaGraph_adj {V : Type*} (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (t : ℕ) (p : ℝ) (u w : V) :
    (metaGraph μ t p).Adj u w ↔ u ≠ w ∧ IsClose μ t p u w := Iff.rfl

/-- Every vertex `(t, p)`-close to `v` belongs to the connected component of `v` in
`metaGraph μ t p`. -/
theorem closeFinset_subset_connectedComponent_metaGraph {V : Type*} [Fintype V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (t : ℕ) (p : ℝ) (v : V) :
    (closeFinset μ t p v : Set V) ⊆
      ((metaGraph μ t p).connectedComponentMk v).supp := by
  intro w hw
  have hclose : IsClose μ t p v w := (mem_closeFinset_iff μ t p v w).mp (Finset.mem_coe.mp hw)
  rw [ConnectedComponent.mem_supp_iff]
  by_cases hvw : v = w
  · subst hvw; rfl
  · exact ConnectedComponent.sound
      ((metaGraph_adj μ t p w v).mpr ⟨Ne.symm hvw, isClose_symm hclose⟩).reachable

/-- Every connected component of the `(⌊700 * √|V|⌋₊, 1 / 9)`-meta-graph on a large RST model has
at least `√|V|` vertices. -/
theorem sqrt_le_card_connectedComponent_supp_metaGraph {V : Type*} [Fintype V] [LinearOrder V]
    (hn : 10 ^ 6 ≤ Fintype.card V) {T : Set (SimpleGraph V)} (hT : ∀ F ∈ T, F.IsTree)
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (hμ : μ Tᶜ = 0)
    (c : (metaGraph μ ⌊700 * Real.sqrt (Fintype.card V)⌋₊ (1 / 9)).ConnectedComponent) :
    Real.sqrt (Fintype.card V) ≤ (Nat.card c.supp : ℝ) := by
  classical
  rcases c.exists_rep with ⟨v, hv⟩
  rw [← hv]
  have hsub : closeFinset μ ⌊700 * Real.sqrt (Fintype.card V)⌋₊ (1 / 9) v ⊆
      ((metaGraph μ ⌊700 * Real.sqrt (Fintype.card V)⌋₊ (1 / 9)).connectedComponentMk v
        |>.supp.toFinset) := fun w hw ↦
    Set.mem_toFinset.mpr (closeFinset_subset_connectedComponent_metaGraph μ _ _ v hw)
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  exact (sqrt_close_vertices_of_card hn hT μ hμ v).trans
    (by exact_mod_cast Finset.card_le_card hsub)

/-- The `(⌊700 * √|V|⌋₊, 1 / 9)`-meta-graph on a large RST model has at most `√|V|` connected
components. -/
theorem card_connectedComponent_metaGraph_le_sqrt {V : Type*} [Fintype V] [LinearOrder V]
    (hn : 10 ^ 6 ≤ Fintype.card V) {T : Set (SimpleGraph V)} (hT : ∀ F ∈ T, F.IsTree)
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (hμ : μ Tᶜ = 0) :
    (Nat.card
      (metaGraph μ ⌊700 * Real.sqrt (Fintype.card V)⌋₊ (1 / 9)).ConnectedComponent : ℝ) ≤
      Real.sqrt (Fintype.card V) := by
  classical
  set M := metaGraph μ ⌊700 * Real.sqrt (Fintype.card V)⌋₊ (1 / 9)
  have : Fintype M.ConnectedComponent := Fintype.ofFinite _
  let compSet : M.ConnectedComponent → Finset V :=
    fun c ↦ Finset.univ.filter (fun w ↦ M.connectedComponentMk w = c)
  have hdisj : ((Finset.univ : Finset M.ConnectedComponent) : Set M.ConnectedComponent)
      |>.PairwiseDisjoint compSet := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
      hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
  have hunion : Finset.univ.biUnion compSet = (Finset.univ : Finset V) := by ext w; simp [compSet]
  have hsum_card : ∑ c : M.ConnectedComponent, ((compSet c).card : ℝ) = (Fintype.card V : ℝ) := by
    rw [← Nat.cast_sum, ← Finset.card_biUnion hdisj, hunion, Finset.card_univ]
  have hge_each : ∀ c : M.ConnectedComponent, Real.sqrt (Fintype.card V) ≤ ((compSet c).card : ℝ) :=
    fun c ↦ by
      have heq : (compSet c).card = Nat.card c.supp := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
        congr 1; ext w; simp [compSet, ConnectedComponent.mem_supp_iff]
      rw [heq]
      exact sqrt_le_card_connectedComponent_supp_metaGraph hn hT μ hμ c
  have hmul_le : (Nat.card M.ConnectedComponent : ℝ) * Real.sqrt (Fintype.card V) ≤
      (Fintype.card V : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    calc (Fintype.card M.ConnectedComponent : ℝ) * Real.sqrt (Fintype.card V)
        = ∑ _c : M.ConnectedComponent, Real.sqrt (Fintype.card V) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ c : M.ConnectedComponent, ((compSet c).card : ℝ) :=
          Finset.sum_le_sum fun c _ ↦ hge_each c
      _ = (Fintype.card V : ℝ) := hsum_card
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Fintype.card V))
  have hsq : (Fintype.card V : ℝ) = Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  nlinarith

end MetaGraph

/-! ### Meta-graph schedule, geometric waiting bound, and Theorem `thm:general-upper` -/

section GeneralUpper

private inductive MetaStep (V : Type*)
  | metaEdge (u v : V)
  | jump (u v : V)

private def MetaStep.src {V : Type*} : MetaStep V → V
  | .metaEdge u _ => u
  | .jump u _ => u

private def MetaStep.dst {V : Type*} : MetaStep V → V
  | .metaEdge _ v => v
  | .jump _ v => v

private def countJumps {V : Type*} : List (MetaStep V) → ℕ
  | [] => 0
  | .jump _ _ :: rest => 1 + countJumps rest
  | .metaEdge _ _ :: rest => countJumps rest

private noncomputable def metaEdgeProbs {V : Type*} : List (MetaStep V) → List ℝ
  | [] => []
  | .jump _ _ :: rest => metaEdgeProbs rest
  | .metaEdge _ _ :: rest => (1 / 9 : ℝ) :: metaEdgeProbs rest

private def stepTargets {V : Type*} : List (MetaStep V) → Set V
  | [] => ∅
  | s :: rest => {s.dst} ∪ stepTargets rest

private lemma mem_stepTargets_iff {V : Type*} {x : V} {steps : List (MetaStep V)} :
    x ∈ stepTargets steps ↔ ∃ s ∈ steps, s.dst = x := by
  induction steps with
  | nil => simp [stepTargets]
  | cons s rest ih =>
    simp only [stepTargets, Set.mem_union, Set.mem_singleton_iff, ih, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨s, Or.inl rfl, hx.symm⟩)
      fun ⟨t, ht, htx⟩ ↦ ⟨t, Or.inr ht, htx⟩,
      fun ⟨t, ht, htx⟩ ↦ ht.elim (fun hts ↦ Or.inl (htx.symm.trans (congrArg _ hts)))
        fun htr ↦ Or.inr ⟨t, htr, htx⟩⟩

private def IsChainFromTo {V : Type*} (a b : V) : List (MetaStep V) → Prop
  | [] => a = b
  | s :: rest => s.src = a ∧ IsChainFromTo s.dst b rest

private lemma isChainFromTo_append {V : Type*} {a b c : V} {s₁ s₂ : List (MetaStep V)}
    (h₁ : IsChainFromTo a b s₁) (h₂ : IsChainFromTo b c s₂) :
    IsChainFromTo a c (s₁ ++ s₂) := by
  induction s₁ generalizing a with
  | nil => dsimp only [IsChainFromTo] at h₁; subst h₁; exact h₂
  | cons s rest ih => exact ⟨h₁.1, ih h₁.2⟩

private lemma stepTargets_append {V : Type*} (s₁ s₂ : List (MetaStep V)) :
    stepTargets (s₁ ++ s₂) = stepTargets s₁ ∪ stepTargets s₂ := by
  ext x; simp [mem_stepTargets_iff, List.mem_append, or_and_right, exists_or]

private lemma countJumps_append {V : Type*} (s₁ s₂ : List (MetaStep V)) :
    countJumps (s₁ ++ s₂) = countJumps s₁ + countJumps s₂ := by
  induction s₁ with
  | nil => simp [countJumps]
  | cons s rest ih => cases s <;> simp [countJumps, ih, Nat.add_assoc]

private lemma metaEdgeProbs_append {V : Type*} (s₁ s₂ : List (MetaStep V)) :
    metaEdgeProbs (s₁ ++ s₂) = metaEdgeProbs s₁ ++ metaEdgeProbs s₂ := by
  induction s₁ with
  | nil => simp [metaEdgeProbs]
  | cons s rest ih => cases s <;> simp [metaEdgeProbs, ih]

private lemma metaEdgeProbs_eq_replicate {V : Type*} (steps : List (MetaStep V)) :
    metaEdgeProbs steps = List.replicate (metaEdgeProbs steps).length (1 / 9 : ℝ) := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | jump u v => simpa [metaEdgeProbs] using ih
    | metaEdge u v =>
      simp only [metaEdgeProbs, List.length_cons, List.replicate_succ]
      exact congrArg ((1 / 9 : ℝ) :: ·) ih

/-- Sequential reachability schedule over blocks of length `L` (for `.metaEdge` steps, with budget
`b`) and deterministic shifts of length `D` (for `.jump` steps). -/
private def CanFollowMetaSchedule {V : Type*} (G : TemporalGraph V) (L D : ℕ) :
    List (MetaStep V) → ℕ → Prop
  | [], _ => True
  | .jump _ _ :: rest, b => CanFollowMetaSchedule (shift G D) L D rest b
  | .metaEdge _ _ :: _, 0 => False
  | .metaEdge u v :: rest, b + 1 =>
      (ReachableIn G L u v ∧ CanFollowMetaSchedule (shift G L) L D rest b) ∨
      CanFollowMetaSchedule (shift G L) L D (.metaEdge u v :: rest) b

@[simp]
private lemma canFollowMetaSchedule_nil {V : Type*} (G : TemporalGraph V) (L D b : ℕ) :
    CanFollowMetaSchedule G L D [] b = True := by
  rw [CanFollowMetaSchedule]

@[simp]
private lemma canFollowMetaSchedule_jump {V : Type*} (G : TemporalGraph V) (L D : ℕ)
    (u v : V) (rest : List (MetaStep V)) (b : ℕ) :
    CanFollowMetaSchedule G L D (.jump u v :: rest) b =
      CanFollowMetaSchedule (shift G D) L D rest b := by
  rw [CanFollowMetaSchedule]

@[simp]
private lemma canFollowMetaSchedule_metaEdge_zero {V : Type*} (G : TemporalGraph V) (L D : ℕ)
    (u v : V) (rest : List (MetaStep V)) :
    CanFollowMetaSchedule G L D (.metaEdge u v :: rest) 0 = False := by
  rw [CanFollowMetaSchedule]

@[simp]
private lemma canFollowMetaSchedule_metaEdge_succ {V : Type*} (G : TemporalGraph V) (L D : ℕ)
    (u v : V) (rest : List (MetaStep V)) (b : ℕ) :
    CanFollowMetaSchedule G L D (.metaEdge u v :: rest) (b + 1) =
      ((ReachableIn G L u v ∧ CanFollowMetaSchedule (shift G L) L D rest b) ∨
        CanFollowMetaSchedule (shift G L) L D (.metaEdge u v :: rest) b) := by
  rw [CanFollowMetaSchedule]

private lemma canFollowMetaSchedule_congr {V : Type*} (L D b : ℕ) (steps : List (MetaStep V)) :
    ∀ {G₁ G₂ : TemporalGraph V},
      (∀ t < countJumps steps * D + b * L, G₁ t = G₂ t) →
      (CanFollowMetaSchedule G₁ L D steps b ↔ CanFollowMetaSchedule G₂ L D steps b) := by
  induction b generalizing steps with
  | zero =>
    induction steps with
    | nil => intro _ _ _; simp
    | cons s rest ihs =>
      intro G₁ G₂ h
      cases s with
      | metaEdge u v => simp
      | jump u v =>
        simp only [canFollowMetaSchedule_jump]
        simp only [countJumps, Nat.add_mul, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at h
        exact ihs fun t ht ↦ by
          simp only [Nat.zero_mul, Nat.add_zero] at ht
          simp only [shift_apply]; exact h (D + t) (by omega)
  | succ b ihb =>
    induction steps with
    | nil => intro _ _ _; simp
    | cons s rest ihs =>
      intro G₁ G₂ h
      cases s with
      | jump u v =>
        simp only [canFollowMetaSchedule_jump]
        simp only [countJumps, Nat.add_mul, Nat.one_mul] at h
        exact ihs fun t ht ↦ by simp only [shift_apply]; exact h (D + t) (by nlinarith)
      | metaEdge u v =>
        simp only [canFollowMetaSchedule_metaEdge_succ]
        simp only [countJumps] at h
        have hreach : ReachableIn G₁ L u v ↔ ReachableIn G₂ L u v :=
          reachableIn_congr (fun s hs ↦ h s (by nlinarith)) u v
        have hrest := ihb rest (G₁ := shift G₁ L) (G₂ := shift G₂ L) fun t ht ↦ by
          simp only [shift_apply]; exact h (L + t) (by nlinarith)
        have hrec := ihb (.metaEdge u v :: rest) (G₁ := shift G₁ L) (G₂ := shift G₂ L)
          fun t ht ↦ by
            simp only [countJumps] at ht
            simp only [shift_apply]; exact h (L + t) (by nlinarith)
        exact or_congr (and_congr hreach hrest) hrec

private lemma measurableSet_not_canFollowMetaSchedule {V : Type*} [Finite V] (L D : ℕ)
    (steps : List (MetaStep V)) (b : ℕ) :
    MeasurableSet {G : TemporalGraph V | ¬ CanFollowMetaSchedule G L D steps b} :=
  measurableSet_of_prefix (countJumps steps * D + b * L) fun _ _ h ↦
    not_congr (canFollowMetaSchedule_congr L D b steps h)

private lemma canFollowMetaSchedule_of_shift {V : Type*} (L D : ℕ) (steps : List (MetaStep V)) :
    ∀ {G : TemporalGraph V} {b : ℕ},
      CanFollowMetaSchedule (shift G L) L D steps b →
      CanFollowMetaSchedule G L D steps (b + 1) := by
  induction steps with
  | nil => intro _ _ _; simp
  | cons s rest ih =>
    intro G b h
    cases s with
    | metaEdge u v =>
      rw [canFollowMetaSchedule_metaEdge_succ]
      exact Or.inr h
    | jump u v =>
      rw [canFollowMetaSchedule_jump] at h ⊢
      have hcomm : shift (shift G L) D = shift (shift G D) L := by
        rw [shift_shift, shift_shift, Nat.add_comm]
      exact ih (hcomm ▸ h)

private lemma canFollowMetaSchedule_tail {V : Type*} (L D : ℕ) (u v : V)
    (rest : List (MetaStep V)) (b : ℕ) :
    ∀ {G : TemporalGraph V},
      CanFollowMetaSchedule G L D (.metaEdge u v :: rest) b →
      CanFollowMetaSchedule G L D rest b := by
  induction b with
  | zero =>
    intro _ h
    rw [canFollowMetaSchedule_metaEdge_zero] at h
    exact False.elim h
  | succ b ih =>
    intro G h
    rw [canFollowMetaSchedule_metaEdge_succ] at h
    exact h.elim (fun h1 ↦ canFollowMetaSchedule_of_shift L D rest h1.2)
      fun h2 ↦ canFollowMetaSchedule_of_shift L D rest (ih h2)

private lemma failProb_canFollowMetaSchedule_le {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (L D b : ℕ)
    (steps : List (MetaStep V))
    (hclose : ∀ u v, MetaStep.metaEdge u v ∈ steps → IsClose μ L (1 / 9) u v) :
    (rstMeasure μ).real {G | ¬ CanFollowMetaSchedule G L D steps b} ≤
      ProbabilityTheory.geomWaitTail (metaEdgeProbs steps) b := by
  classical
  induction b generalizing steps with
  | zero =>
    induction steps with
    | nil => simp [metaEdgeProbs]
    | cons s rest ihs =>
      cases s with
      | metaEdge u v =>
        simp only [metaEdgeProbs, ProbabilityTheory.geomWaitTail_cons_zero]
        exact probReal_le_one_of_prob _ _
      | jump u v =>
        have hpre : {G : TemporalGraph V | ¬ CanFollowMetaSchedule G L D (.jump u v :: rest) 0} =
            (fun G ↦ shift G D) ⁻¹' {H | ¬ CanFollowMetaSchedule H L D rest 0} := by
          ext G; simp
        rw [hpre, measureReal_shift_preimage μ D
          (measurableSet_not_canFollowMetaSchedule L D rest 0), metaEdgeProbs]
        exact ihs fun x y hxy ↦ hclose x y (List.mem_cons_of_mem _ hxy)
  | succ b ihb =>
    induction steps with
    | nil => simp [metaEdgeProbs]
    | cons s rest ihs =>
      cases s with
      | jump u v =>
        have hpre : {G : TemporalGraph V |
            ¬ CanFollowMetaSchedule G L D (.jump u v :: rest) (b + 1)} =
            (fun G ↦ shift G D) ⁻¹' {H | ¬ CanFollowMetaSchedule H L D rest (b + 1)} := by
          ext G; simp
        rw [hpre, measureReal_shift_preimage μ D
          (measurableSet_not_canFollowMetaSchedule L D rest (b + 1)), metaEdgeProbs]
        exact ihs fun x y hxy ↦ hclose x y (List.mem_cons_of_mem _ hxy)
      | metaEdge u v =>
        let A : Set (TemporalGraph V) := {G | ReachableIn G L u v}
        let F₁ : Set (TemporalGraph V) := {H | ¬ CanFollowMetaSchedule H L D rest b}
        let F₂ : Set (TemporalGraph V) :=
          {H | ¬ CanFollowMetaSchedule H L D (.metaEdge u v :: rest) b}
        have hA_meas : MeasurableSet A :=
          measurableSet_of_prefix L fun _ _ h ↦ reachableIn_congr h u v
        have hF₁_meas : MeasurableSet F₁ := measurableSet_not_canFollowMetaSchedule L D rest b
        have hF₂_meas : MeasurableSet F₂ :=
          measurableSet_not_canFollowMetaSchedule L D (.metaEdge u v :: rest) b
        have hsub : {G : TemporalGraph V |
            ¬ CanFollowMetaSchedule G L D (.metaEdge u v :: rest) (b + 1)} ⊆
            (A ∩ (fun G ↦ shift G L) ⁻¹' F₁) ∪ (Aᶜ ∩ (fun G ↦ shift G L) ⁻¹' F₂) := by
          intro G hnot
          simp only [Set.mem_ofPred_eq, canFollowMetaSchedule_metaEdge_succ, not_or,
            not_and] at hnot
          exact if hA : ReachableIn G L u v then Or.inl ⟨hA, hnot.1 hA⟩ else Or.inr ⟨hA, hnot.2⟩
        have hA_inter : (rstMeasure μ).real (A ∩ (fun G ↦ shift G L) ⁻¹' F₁) =
            (rstMeasure μ).real A * (rstMeasure μ).real F₁ :=
          measureReal_prefix_inter_shift μ L (fun _ _ h ↦ reachableIn_congr h u v) hF₁_meas
        have hAc_inter : (rstMeasure μ).real (Aᶜ ∩ (fun G ↦ shift G L) ⁻¹' F₂) =
            (1 - (rstMeasure μ).real A) * (rstMeasure μ).real F₂ := by
          rw [measureReal_prefix_inter_shift μ L
            (fun _ _ h ↦ not_congr (reachableIn_congr h u v)) hF₂_meas,
            probReal_compl_eq_one_sub hA_meas]
        set p : ℝ := (rstMeasure μ).real A
        have hp_ge : (1 / 9 : ℝ) ≤ p := (isClose_iff ..).mp (hclose u v List.mem_cons_self)
        have hp_le : p ≤ 1 := probReal_le_one_of_prob _ _
        have hF_mono : (rstMeasure μ).real F₁ ≤ (rstMeasure μ).real F₂ :=
          measureReal_mono fun _ hnot hcan ↦ hnot (canFollowMetaSchedule_tail L D u v rest b hcan)
        have ih1 := ihb rest fun x y hxy ↦ hclose x y (List.mem_cons_of_mem _ hxy)
        have ih2 := ihb (.metaEdge u v :: rest) hclose
        have hstep1 : (rstMeasure μ).real
            {G | ¬ CanFollowMetaSchedule G L D (.metaEdge u v :: rest) (b + 1)} ≤
            p * (rstMeasure μ).real F₁ + (1 - p) * (rstMeasure μ).real F₂ :=
          (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq
            (by rw [hA_inter, hAc_inter]))
        have hstep2 : p * (rstMeasure μ).real F₁ + (1 - p) * (rstMeasure μ).real F₂ ≤
            (1 / 9 : ℝ) * (rstMeasure μ).real F₁ + (1 - 1 / 9 : ℝ) * (rstMeasure μ).real F₂ := by
          nlinarith
        have hstep3 : (1 / 9 : ℝ) * (rstMeasure μ).real F₁ +
              (1 - 1 / 9 : ℝ) * (rstMeasure μ).real F₂ ≤
            ProbabilityTheory.geomWaitTail (metaEdgeProbs (.metaEdge u v :: rest)) (b + 1) := by
          simp only [metaEdgeProbs, ProbabilityTheory.geomWaitTail_cons_succ] at ih2 ⊢
          nlinarith [show (rstMeasure μ).real F₁ = _ from rfl,
            show (rstMeasure μ).real F₂ = _ from rfl]
        exact hstep1.trans (hstep2.trans hstep3)

private lemma exploresIn_of_canFollowMetaSchedule {V : Type*} [Fintype V] (L b : ℕ)
    (steps : List (MetaStep V)) :
    ∀ {cur endv : V} {G : TemporalGraph V},
      AlwaysConnected G →
      IsChainFromTo cur endv steps →
      CanFollowMetaSchedule G L (Fintype.card V - 1) steps b →
      ExploresIn G ({cur} ∪ stepTargets steps) cur
        (countJumps steps * (Fintype.card V - 1) + b * L) := by
  induction b generalizing steps with
  | zero =>
    induction steps with
    | nil =>
      intro cur _ G _ _ _
      refine ⟨cur, TemporalWalk.nil G _ cur, ?_⟩
      simp [stepTargets]
    | cons s rest ihs =>
      intro cur endv G hG ⟨hsrc, hch⟩ hcan
      cases s with
      | metaEdge u v =>
        rw [canFollowMetaSchedule_metaEdge_zero] at hcan
        exact False.elim hcan
      | jump u v =>
        dsimp only [MetaStep.src, MetaStep.dst] at hsrc hch
        rw [canFollowMetaSchedule_jump] at hcan
        subst hsrc
        rcases alwaysConnected_reachable_of_card_sub_one hG 0 u v with ⟨w₁⟩
        rw [shift_zero] at w₁
        rcases ihs (hG.shift (Fintype.card V - 1)) hch hcan with ⟨z, w₂, hw₂⟩
        refine ⟨z, (w₁.appendShift w₂).mono
          (by simp only [countJumps, Nat.add_mul, Nat.one_mul]; omega), ?_⟩
        rw [TemporalWalk.visited_mono, TemporalWalk.visited_appendShift]
        rintro x (rfl | rfl | hx_rest)
        · exact Or.inl w₁.start_mem_visited
        · exact Or.inr (hw₂ (Or.inl rfl))
        · exact Or.inr (hw₂ (Or.inr hx_rest))
  | succ b ihb =>
    induction steps with
    | nil =>
      intro cur _ G _ _ _
      refine ⟨cur, TemporalWalk.nil G _ cur, ?_⟩
      simp [stepTargets]
    | cons s rest ihs =>
      intro cur endv G hG ⟨hsrc, hch⟩ hcan
      cases s with
      | jump u v =>
        dsimp only [MetaStep.src, MetaStep.dst] at hsrc hch
        rw [canFollowMetaSchedule_jump] at hcan
        subst hsrc
        rcases alwaysConnected_reachable_of_card_sub_one hG 0 u v with ⟨w₁⟩
        rw [shift_zero] at w₁
        rcases ihs (hG.shift (Fintype.card V - 1)) hch hcan with ⟨z, w₂, hw₂⟩
        refine ⟨z, (w₁.appendShift w₂).mono
          (by simp only [countJumps, Nat.add_mul, Nat.one_mul]; omega), ?_⟩
        rw [TemporalWalk.visited_mono, TemporalWalk.visited_appendShift]
        rintro x (rfl | rfl | hx_rest)
        · exact Or.inl w₁.start_mem_visited
        · exact Or.inr (hw₂ (Or.inl rfl))
        · exact Or.inr (hw₂ (Or.inr hx_rest))
      | metaEdge u v =>
        dsimp only [MetaStep.src, MetaStep.dst] at hsrc hch
        rw [canFollowMetaSchedule_metaEdge_succ] at hcan
        subst hsrc
        rcases hcan with ⟨⟨w₁⟩, hrest⟩ | hretry
        · rcases ihb rest (hG.shift L) hch hrest with ⟨z, w₂, hw₂⟩
          refine ⟨z, (w₁.appendShift w₂).mono
            (by simp only [countJumps, Nat.add_mul, Nat.one_mul]; omega), ?_⟩
          rw [TemporalWalk.visited_mono, TemporalWalk.visited_appendShift]
          rintro x (rfl | rfl | hx_rest)
          · exact Or.inl w₁.start_mem_visited
          · exact Or.inr (hw₂ (Or.inl rfl))
          · exact Or.inr (hw₂ (Or.inr hx_rest))
        · let w₁ : TemporalWalk G L u u := TemporalWalk.nil G L u
          rcases ihb (.metaEdge u v :: rest) (cur := u) (hG.shift L) ⟨rfl, hch⟩ hretry with
            ⟨z, w₂, hw₂⟩
          refine ⟨z, (w₁.appendShift w₂).mono
            (by simp only [countJumps, Nat.add_mul, Nat.one_mul]; omega), ?_⟩
          rw [TemporalWalk.visited_mono, TemporalWalk.visited_appendShift]
          exact fun x hx ↦ Or.inr (hw₂ hx)

private lemma geomWaitTail_replicate_one_ninth_le_exp {Q n : ℕ} (hQ : Q ≤ 2 * n) :
    ProbabilityTheory.geomWaitTail (List.replicate Q (1 / 9 : ℝ)) (280 * n) ≤
      Real.exp (-(n : ℝ)) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ_pos
  · simp [Real.exp_nonneg]
  · set qs : List ℝ := List.replicate Q (1 / 9 : ℝ)
    have hm_eq : (qs.map (·⁻¹)).sum = 9 * (Q : ℝ) := by
      simp only [qs, List.map_replicate, List.sum_replicate, nsmul_eq_mul]; ring
    set m : ℝ := (qs.map (·⁻¹)).sum
    have hm_ge : (9 : ℝ) ≤ m := by
      rw [hm_eq]; linarith [show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ_pos]
    have hm_pos : 0 < m := by linarith
    have hm_le : m ≤ 18 * (n : ℝ) := by
      rw [hm_eq]; linarith [show (Q : ℝ) ≤ 2 * (n : ℝ) by exact_mod_cast hQ]
    set lam : ℝ := 280 * (n : ℝ) / m
    have hlam_ge : (140 / 9 : ℝ) ≤ lam := (le_div_iff₀ hm_pos).mpr (by linarith)
    have hlam_mul : lam * m = 280 * (n : ℝ) := div_mul_cancel₀ _ hm_pos.ne'
    have hjanson := ProbabilityTheory.geomWaitTail_le_exp (qs := qs) (p₀ := 1 / 9) (lam := lam)
      (by norm_num)
      (fun q hq ↦ by rw [(List.mem_replicate.mp hq).2])
      (fun q hq ↦ by rw [(List.mem_replicate.mp hq).2]; norm_num)
      (by linarith)
      (n := 280 * n)
      (by change lam * m ≤ ((280 * n : ℕ) : ℝ); rw [hlam_mul]; push_cast; exact le_rfl)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [← Real.log_exp 2]; exact Real.log_le_log (by norm_num) he2
    have hlam4_pos : 0 < lam / 4 := by linarith
    have hlog_l4 : Real.log (lam / 4) + 1 ≤ lam / 4 := by
      simpa [Real.exp_log hlam4_pos] using Real.add_one_le_exp (Real.log (lam / 4))
    have hlog_lam : Real.log lam ≤ lam / 4 + 1 := by
      rw [show lam = 4 * (lam / 4) by ring, Real.log_mul (by norm_num) hlam4_pos.ne']; linarith
    have hexp_le : -(1 / 9 : ℝ) * m * (lam - 1 - Real.log lam) ≤ -(n : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left (show 3 * lam / 4 - 2 ≤ lam - 1 - Real.log lam by
        linarith) hm_pos.le
      rw [show m * (3 * lam / 4 - 2) = 3 * (lam * m) / 4 - 2 * m by ring, hlam_mul] at h2
      linarith
    exact hjanson.trans (Real.exp_le_exp.mpr hexp_le)

private lemma isChainFromTo_map_metaEdge {W V : Type*} (f : W → V) :
    ∀ (l : List (W × W)) (a b : W),
      l.IsChain (fun p q ↦ p.2 = q.1) →
      (l = [] → a = b) →
      (∀ p, l.head? = some p → p.1 = a) →
      (∀ p, l.getLast? = some p → p.2 = b) →
      IsChainFromTo (f a) (f b) (l.map fun p ↦ MetaStep.metaEdge (f p.1) (f p.2))
  | [], a, b, _, hnil, _, _ => by simp [IsChainFromTo, hnil rfl]
  | [p], a, b, _, _, hhd, hlast => by
    simp [IsChainFromTo, MetaStep.src, MetaStep.dst, hhd p rfl, hlast p rfl]
  | p :: q :: rest, a, b, hch, _, hhd, hlast => by
    rw [List.isChain_cons_cons] at hch
    refine ⟨congrArg f (hhd p rfl), ?_⟩
    exact isChainFromTo_map_metaEdge f (q :: rest) p.2 b hch.2 (by simp)
      (fun x hx ↦ by simp only [List.head?_cons, Option.some.injEq] at hx; exact hx ▸ hch.1.symm)
      (fun x hx ↦ hlast x (by simpa using hx))

private def chainComponents {V : Type*} (compSteps : V → List (MetaStep V)) :
    V → List V → List (MetaStep V)
  | r, [] => compSteps r
  | r, r' :: rs => compSteps r ++ MetaStep.jump r r' :: chainComponents compSteps r' rs

private lemma chainComponents_spec {V : Type*} (compSteps : V → List (MetaStep V))
    (hloop : ∀ r, IsChainFromTo r r (compSteps r))
    (hjumps : ∀ r, countJumps (compSteps r) = 0)
    (hprobs : ∀ r, (metaEdgeProbs (compSteps r)).length = (compSteps r).length) :
    ∀ (rs : List V) (r₀ : V),
      (∃ endv : V, IsChainFromTo r₀ endv (chainComponents compSteps r₀ rs)) ∧
      countJumps (chainComponents compSteps r₀ rs) = rs.length ∧
      (metaEdgeProbs (chainComponents compSteps r₀ rs)).length =
        ((r₀ :: rs).map fun r ↦ (compSteps r).length).sum ∧
      (∀ r ∈ r₀ :: rs, {r} ∪ stepTargets (compSteps r) ⊆
        {r₀} ∪ stepTargets (chainComponents compSteps r₀ rs)) ∧
      (∀ u v, MetaStep.metaEdge u v ∈ chainComponents compSteps r₀ rs →
        ∃ r ∈ r₀ :: rs, MetaStep.metaEdge u v ∈ compSteps r)
  | [], r₀ => ⟨⟨r₀, hloop r₀⟩, hjumps r₀, by simp [chainComponents, hprobs r₀],
      fun r hr ↦ by rw [List.mem_singleton.mp hr]; rfl,
      fun _ _ h ↦ ⟨r₀, List.mem_cons_self, h⟩⟩
  | r₁ :: rs, r₀ => by
    rcases chainComponents_spec compSteps hloop hjumps hprobs rs r₁ with
      ⟨⟨endv, hch_rest⟩, hcj_rest, hlen_rest, hvis_rest, hmem_rest⟩
    refine ⟨⟨endv, isChainFromTo_append (hloop r₀) ⟨rfl, hch_rest⟩⟩,
      by simp [chainComponents, countJumps_append, countJumps, hjumps r₀, hcj_rest, Nat.add_comm],
      by simp [chainComponents, metaEdgeProbs_append, metaEdgeProbs, hprobs r₀, hlen_rest],
      fun r hr x hx ↦ ?_, fun u v huv ↦ ?_⟩
    · simp only [chainComponents, stepTargets_append, stepTargets, MetaStep.dst]
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hx.elim Or.inl fun hx' ↦ Or.inr (Or.inl hx')
      · exact (hvis_rest r hr' hx).elim (fun hx' ↦ Or.inr (Or.inr (Or.inl hx')))
          fun hx' ↦ Or.inr (Or.inr (Or.inr hx'))
    · simp only [chainComponents, List.mem_append, List.mem_cons] at huv
      rcases huv with h₁ | h₂ | h₃
      · exact ⟨r₀, List.mem_cons_self, h₁⟩
      · cases h₂
      · rcases hmem_rest u v h₃ with ⟨r, hr, hmem⟩
        exact ⟨r, List.mem_cons_of_mem _ hr, hmem⟩

private lemma exists_full_metaSchedule {V : Type*} [Fintype V] [LinearOrder V]
    (hn : 10 ^ 6 ≤ Fintype.card V) {T : Set (SimpleGraph V)} (hT : ∀ F ∈ T, F.IsTree)
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (hμ : μ Tᶜ = 0) :
    let L := ⌊700 * Real.sqrt (Fintype.card V)⌋₊
    ∃ (r₀ endv : V) (steps : List (MetaStep V)),
      IsChainFromTo r₀ endv steps ∧
      {r₀} ∪ stepTargets steps = Set.univ ∧
      ((countJumps steps + 1 : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card V) ∧
      (metaEdgeProbs steps).length ≤ 2 * Fintype.card V ∧
      (∀ u v, MetaStep.metaEdge u v ∈ steps → IsClose μ L (1 / 9) u v) := by
  classical
  intro L
  set M := metaGraph μ L (1 / 9)
  let compFinset : M.ConnectedComponent → Finset V :=
    fun c ↦ Finset.univ.filter (fun w ↦ M.connectedComponentMk w = c)
  have hcomp_ne : ∀ c : M.ConnectedComponent, (compFinset c).Nonempty := fun c ↦ by
    rcases c.exists_rep with ⟨w, rfl⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩
  let compRep : M.ConnectedComponent → V := fun c ↦ (compFinset c).min' (hcomp_ne c)
  have hcompRep_mk : ∀ c : M.ConnectedComponent, M.connectedComponentMk (compRep c) = c :=
    fun c ↦ (Finset.mem_filter.mp (Finset.min'_mem (compFinset c) (hcomp_ne c))).2
  let repsFinset : Finset V := Finset.univ.filter (fun v ↦ compRep (M.connectedComponentMk v) = v)
  have hv_pos : 0 < Fintype.card V := by omega
  obtain ⟨v_any⟩ := Fintype.card_pos_iff.mp hv_pos
  have hreps_ne : repsFinset.Nonempty :=
    ⟨compRep (M.connectedComponentMk v_any),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcompRep_mk]⟩⟩
  have hreps_disj : (repsFinset : Set V).PairwiseDisjoint
      (fun r ↦ compFinset (M.connectedComponentMk r)) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    have hc := (Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2
    exact hne ((Finset.mem_filter.mp hr₁).2.symm.trans
      ((congrArg compRep hc).trans (Finset.mem_filter.mp hr₂).2))
  have hreps_union : repsFinset.biUnion (fun r ↦ compFinset (M.connectedComponentMk r)) =
      Finset.univ := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact ⟨compRep (M.connectedComponentMk w),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcompRep_mk]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcompRep_mk _).symm⟩⟩
  have hreps_sum : ∑ r ∈ repsFinset, (compFinset (M.connectedComponentMk r)).card =
      Fintype.card V := by
    rw [← Finset.card_biUnion hreps_disj, hreps_union, Finset.card_univ]
  have hreps_card_le_sqrt : (repsFinset.card : ℝ) ≤ Real.sqrt (Fintype.card V) := by
    have hge_each : ∀ r : V,
        Real.sqrt (Fintype.card V) ≤ ((compFinset (M.connectedComponentMk r)).card : ℝ) :=
      fun r ↦ by
        have heq : (compFinset (M.connectedComponentMk r)).card =
            Nat.card (M.connectedComponentMk r).supp := by
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
          congr 1; ext w; simp [compFinset, ConnectedComponent.mem_supp_iff]
        rw [heq]
        exact sqrt_le_card_connectedComponent_supp_metaGraph hn hT μ hμ (M.connectedComponentMk r)
    have hmul : (repsFinset.card : ℝ) * Real.sqrt (Fintype.card V) ≤ (Fintype.card V : ℝ) := by
      calc (repsFinset.card : ℝ) * Real.sqrt (Fintype.card V)
          = ∑ _r ∈ repsFinset, Real.sqrt (Fintype.card V) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ repsFinset, ((compFinset (M.connectedComponentMk r)).card : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ hge_each r
        _ = (Fintype.card V : ℝ) := by exact_mod_cast hreps_sum
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hv_pos)
    have hsq : (Fintype.card V : ℝ) = Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
    nlinarith
  have hex_comp_steps : ∀ r : V, ∃ sc : List (MetaStep V),
      IsChainFromTo r r sc ∧
      countJumps sc = 0 ∧
      (metaEdgeProbs sc).length = sc.length ∧
      (compFinset (M.connectedComponentMk r) : Set V) ⊆ {r} ∪ stepTargets sc ∧
      sc.length ≤ 2 * (compFinset (M.connectedComponentMk r)).card ∧
      (∀ u v, MetaStep.metaEdge u v ∈ sc → IsClose μ L (1 / 9) u v) := fun r ↦ by
    let S_r : Set V := (M.connectedComponentMk r).supp
    let r' : S_r := ⟨r, ConnectedComponent.connectedComponentMk_mem⟩
    have hconn_r : (M.induce S_r).Connected := by
      have : Nonempty S_r := ⟨r'⟩
      refine ⟨fun x y ↦ ?_⟩
      rcases ConnectedComponent.exact (x.2.trans y.2.symm) with ⟨p⟩
      refine ⟨p.induce S_r fun z hz ↦ ?_⟩
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.sound
        (p.reachable_of_mem_support (Walk.start_mem_support p) hz)).symm.trans x.2
    let w₀ : Sym2 S_r → ℝ := fun _ ↦ 0
    let T_r : SimpleGraph S_r := kruskalForest (M.induce S_r) w₀
    have htree : T_r.IsTree := kruskalForest_isTree_of_connected w₀ hconn_r
    rcases exists_directedTour_of_isTree htree r' with ⟨tour⟩
    let sc : List (MetaStep V) := tour.steps.map fun p ↦ MetaStep.metaEdge p.1.1 p.2.1
    refine ⟨sc,
      isChainFromTo_map_metaEdge Subtype.val tour.steps r' r' tour.chain
        (fun _ ↦ rfl) tour.start_eq tour.end_eq,
      ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [sc]; generalize tour.steps = l; induction l with
      | nil => rfl | cons _ _ ih => simpa [countJumps] using ih
    · dsimp only [sc]; generalize tour.steps = l; induction l with
      | nil => rfl | cons _ _ ih => simp [metaEdgeProbs, ih]
    · intro w hw
      have hw_supp : w ∈ S_r := by
        dsimp only [S_r]; rw [ConnectedComponent.mem_supp_iff]
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      rcases tour.visits_all ⟨w, hw_supp⟩ with heq | ⟨p, hp, hpw⟩
      · exact Or.inl (congrArg Subtype.val heq)
      · exact Or.inr (mem_stepTargets_iff.mpr
          ⟨MetaStep.metaEdge p.1.1 p.2.1, List.mem_map_of_mem hp, congrArg Subtype.val hpw⟩)
    · have : Fintype T_r.edgeSet := Fintype.ofFinite _
      have hlen : sc.length ≤ 2 * T_r.edgeFinset.card := by
        simpa [sc, List.length_map] using tour.length_le
      have hcomp1 : Nat.card T_r.ConnectedComponent = 1 :=
        SimpleGraph.card_connectedComponent_eq_one_iff.mpr htree.connected
      have hedges := card_edgeFinset_add_card_components htree.isAcyclic
      rw [hcomp1] at hedges
      have hcard_S : Fintype.card S_r = (compFinset (M.connectedComponentMk r)).card := by
        rw [← Set.toFinset_card]; congr 1
        ext w; simp [compFinset, S_r, ConnectedComponent.mem_supp_iff]
      omega
    · intro u v hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, hEq⟩
      injection hEq with hu hv
      subst hu hv
      have hadj_ind : (M.induce S_r).Adj p.1 p.2 := kruskalForest_le _ w₀ (tour.valid p hp)
      exact ((metaGraph_adj μ L (1 / 9) p.1.1 p.2.1).mp hadj_ind).2
  choose compSteps hcomp_loop hcomp_jumps hcomp_probs hcomp_vis hcomp_len hcomp_close using
    hex_comp_steps
  let reps : List V := repsFinset.sort (· ≤ ·)
  have hreps_len : reps.length = repsFinset.card := Finset.length_sort (· ≤ ·)
  have hreps_nd : reps.Nodup := Finset.sort_nodup _ _
  cases hreps_eq : reps with
  | nil =>
    have : repsFinset.card = 0 := by rw [← hreps_len, hreps_eq]; rfl
    exact absurd (Finset.card_pos.mpr hreps_ne) (by omega)
  | cons r₀ rs =>
    rcases chainComponents_spec compSteps hcomp_loop hcomp_jumps hcomp_probs rs r₀ with
      ⟨⟨endv, hch⟩, hcj, hlen, hvis, hmem⟩
    refine ⟨r₀, endv, chainComponents compSteps r₀ rs, hch, ?_, ?_, ?_, ?_⟩
    · apply Set.eq_univ_of_forall; intro w
      have hw_univ : w ∈ repsFinset.biUnion (fun r ↦ compFinset (M.connectedComponentMk r)) := by
        rw [hreps_union]; exact Finset.mem_univ w
      rcases Finset.mem_biUnion.mp hw_univ with ⟨r, hr_mem, hw_comp⟩
      exact hvis r (hreps_eq ▸ (Finset.mem_sort (r := (· ≤ ·))).mpr hr_mem)
        (hcomp_vis r (Finset.mem_coe.mpr hw_comp))
    · rw [hcj, show rs.length + 1 = repsFinset.card by simpa [hreps_eq] using hreps_len]
      exact hreps_card_le_sqrt
    · rw [hlen, ← List.sum_toFinset _ (hreps_eq ▸ hreps_nd),
        show (r₀ :: rs).toFinset = repsFinset by
          ext x; rw [List.mem_toFinset, ← hreps_eq, Finset.mem_sort]]
      calc ∑ r ∈ repsFinset, (compSteps r).length
          ≤ ∑ r ∈ repsFinset, 2 * (compFinset (M.connectedComponentMk r)).card :=
            Finset.sum_le_sum fun r _ ↦ hcomp_len r
        _ = 2 * Fintype.card V := by rw [← Finset.mul_sum, hreps_sum]
    · intro u v huv
      rcases hmem u v huv with ⟨r, _, hmem_r⟩
      exact hcomp_close r u v hmem_r

/-- **Theorem `thm:general-upper`** (general finite vertex set, `ℕ∞`-cast formulation): in any
Random Spanning Tree model on a finite vertex set `V` of cardinality `|V| ≥ 10 ^ 6`, the
exploration time satisfies `texp G ≤ ⌊200000 * |V| ^ (3 / 2)⌋₊` with probability at least
`1 - exp (-|V|)`. -/
theorem general_exploration_upper_bound_natCast_of_card {V : Type*} [Fintype V] [LinearOrder V]
    (hn : 10 ^ 6 ≤ Fintype.card V) {T : Set (SimpleGraph V)} (hT : ∀ F ∈ T, F.IsTree)
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (hμ : μ Tᶜ = 0) :
    1 - Real.exp (-(Fintype.card V : ℝ)) ≤
      (rstMeasure μ).real
        {G | texp G ≤ ((⌊200000 * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2)⌋₊ : ℕ) : ℕ∞)} := by
  set n : ℕ := Fintype.card V
  set L : ℕ := ⌊700 * Real.sqrt n⌋₊
  set D : ℕ := n - 1
  rcases exists_full_metaSchedule hn hT μ hμ with
    ⟨r₀, endv, steps, hch, huniv, hjumps_le, hlen_le, hclose⟩
  have hfail_le : (rstMeasure μ).real
      {G | ¬ CanFollowMetaSchedule (shift G D) L D steps (280 * n)} ≤ Real.exp (-(n : ℝ)) := by
    have hpre : {G : TemporalGraph V | ¬ CanFollowMetaSchedule (shift G D) L D steps (280 * n)} =
        (fun G ↦ shift G D) ⁻¹' {H | ¬ CanFollowMetaSchedule H L D steps (280 * n)} := rfl
    rw [hpre, measureReal_shift_preimage μ D
      (measurableSet_not_canFollowMetaSchedule L D steps (280 * n))]
    exact (failProb_canFollowMetaSchedule_le μ L D (280 * n) steps hclose).trans
      (by rw [metaEdgeProbs_eq_replicate]
          exact geomWaitTail_replicate_one_ninth_le_exp hlen_le)
  let good : Set (TemporalGraph V) :=
    {G | CanFollowMetaSchedule (shift G D) L D steps (280 * n)}
  have hgood_meas : MeasurableSet good := by
    rw [← compl_compl good]
    exact ((measurableSet_not_canFollowMetaSchedule L D steps (280 * n)).preimage
      (measurable_shift D)).compl
  have hgood_prob : 1 - Real.exp (-(n : ℝ)) ≤ (rstMeasure μ).real good := by
    have hc : (rstMeasure μ).real goodᶜ = 1 - (rstMeasure μ).real good :=
      probReal_compl_eq_one_sub hgood_meas
    have hfail' : (rstMeasure μ).real goodᶜ ≤ Real.exp (-(n : ℝ)) := hfail_le
    linarith
  set T_tot : ℕ := D + (countJumps steps * D + (280 * n) * L)
  have hT_tot_le : T_tot ≤ ⌊200000 * (n : ℝ) ^ ((3 : ℝ) / 2)⌋₊ := by
    apply Nat.le_floor
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hrpow : (n : ℝ) * Real.sqrt n = (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
    have hD_le : (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hL_le : (L : ℝ) ≤ 700 * Real.sqrt n := Nat.floor_le (by positivity)
    have h1 : ((D + countJumps steps * D : ℕ) : ℝ) ≤ (n : ℝ) * Real.sqrt n := by
      rw [show D + countJumps steps * D = (countJumps steps + 1) * D by ring, Nat.cast_mul]
      exact (mul_le_mul hjumps_le hD_le (Nat.cast_nonneg D) (Real.sqrt_nonneg n)).trans_eq
        (mul_comm _ _)
    have h2 : ((280 * n * L : ℕ) : ℝ) ≤ 196000 * ((n : ℝ) * Real.sqrt n) := by
      push_cast; nlinarith
    rw [show T_tot = (D + countJumps steps * D) + 280 * n * L by ring, Nat.cast_add, ← hrpow]
    nlinarith [Real.sqrt_nonneg n]
  have hae : good ≤ᵐ[rstMeasure μ]
      {G | texp G ≤ ((⌊200000 * (n : ℝ) ^ ((3 : ℝ) / 2)⌋₊ : ℕ) : ℕ∞)} := by
    filter_upwards [rstMeasure_ae_alwaysConnected hT μ hμ] with G hG hcan
    have hle_tot : texp G ≤ (T_tot : ℕ∞) := by
      rw [texp_le_natCast_iff]
      intro v₀
      rcases alwaysConnected_reachable_of_card_sub_one hG 0 v₀ r₀ with ⟨w₀⟩
      rw [shift_zero] at w₀
      rcases exploresIn_of_canFollowMetaSchedule L (280 * n) steps (hG.shift D) hch hcan with
        ⟨z, w₁, hw₁⟩
      rw [huniv] at hw₁
      exact ⟨z, w₀.appendShift w₁,
        TemporalWalk.visited_appendShift w₀ w₁ ▸ hw₁.trans Set.subset_union_right⟩
    exact hle_tot.trans (by exact_mod_cast hT_tot_le)
  exact hgood_prob.trans (by
    simp only [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae))

/-- **Theorem `thm:general-upper`** (`ℕ∞`-cast formulation on `Fin n`): for sufficiently large
`n`, in any Random Spanning Tree model `(T, μ)` on `Fin n`, `texp G ≤ ⌊200000 * n ^ (3 / 2)⌋₊`
holds with probability at least `1 - exp (-n)`. -/
theorem general_exploration_upper_bound_natCast :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ (T : Set (SimpleGraph (Fin n))), (∀ F ∈ T, F.IsTree) →
        ∀ (μ : Measure (SimpleGraph (Fin n))) [IsProbabilityMeasure μ], μ Tᶜ = 0 →
          1 - Real.exp (-(n : ℝ)) ≤
            (rstMeasure μ).real
              {G | texp G ≤ ((⌊200000 * (n : ℝ) ^ ((3 : ℝ) / 2)⌋₊ : ℕ) : ℕ∞)} :=
  ⟨10 ^ 6, fun n hn T hT μ _ hμ ↦ by
    simpa only [Fintype.card_fin] using
      general_exploration_upper_bound_natCast_of_card (V := Fin n) (by simpa using hn) hT μ hμ⟩

/-- **Theorem `thm:general-upper`**: there exists a positive constant `C > 0` such that for all
sufficiently large `n` and every Random Spanning Tree model `(T, μ)` on `Fin n`, the exploration
time satisfies `texp G ≤ C * n ^ (3 / 2)` with probability at least `1 - exp (-n)`. -/
theorem general_exploration_upper_bound :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ (n : ℕ), N₀ ≤ n →
        ∀ (T : Set (SimpleGraph (Fin n))), (∀ F ∈ T, F.IsTree) →
          ∀ (μ : Measure (SimpleGraph (Fin n))) [IsProbabilityMeasure μ], μ Tᶜ = 0 →
            1 - Real.exp (-(n : ℝ)) ≤
              (rstMeasure μ).real
                {G | ENat.toENNReal (texp G) ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((3 : ℝ) / 2))} := by
  refine ⟨200000, 10 ^ 6, by norm_num, fun n hn T hT μ _ hμ ↦ ?_⟩
  have hnat := general_exploration_upper_bound_natCast_of_card (V := Fin n)
    (by simpa using hn) hT μ hμ
  simp only [Fintype.card_fin] at hnat
  refine hnat.trans (measureReal_mono fun G hG ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hG ⊢
  set M : ℕ := ⌊200000 * (n : ℝ) ^ ((3 : ℝ) / 2)⌋₊
  have h1 : ENat.toENNReal (texp G) ≤ ENat.toENNReal (M : ℕ∞) := ENat.toENNReal_mono hG
  have h2 : ENat.toENNReal (M : ℕ∞) = ENNReal.ofReal (M : ℝ) := by simp [ENNReal.ofReal_natCast]
  have h3 : (M : ℝ) ≤ 200000 * (n : ℝ) ^ ((3 : ℝ) / 2) := Nat.floor_le (by positivity)
  exact (h1.trans_eq h2).trans (ENNReal.ofReal_le_ofReal h3)

end GeneralUpper

end Papers.arxiv_2508_03361
