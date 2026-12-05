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

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2508_03361.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Online Exploration Lower Bounds

Formalization of the randomized online exploration lower bounds in Baguley, Göbel, Klodt,
Skretas, Sylvester, and Zamaraev, *Temporal Exploration of Random Spanning Tree Models*
(`arXiv:2508.03361v1`), proved under standard Lean axioms.

## Main declarations

- `BoxPlayer`, `BoxPlayer.guess`, `BoxPlayer.hits`, `BoxPlayer.hitsEmb`: online box-opening
  algorithms and hit counters.
- `BoxPlayer.hasLaw_hitIndicators`, `hasLaw_hits_binomial`, `stochDom_hitsEmb_binomial`,
  `jimmysPrinciple_subset_nat`, `measureReal_hits_eq_zero`: `Prop:JimmysPrinciple` (App. A.2).
- `ladderGraph`, `ladderTree`, `not_exists_simpleGraph_three_mul_sub_two_edges_four`,
  `not_exists_simpleGraph_three_mul_sub_two_edges_six`, `online_lower_bound_ladder`,
  `online_lower_bound_exact_edges_of_ge_eight`: `prop:online-lower-bound` (Sec. 4) and erratum.
- `starAt`, `starAt_isTree`, `online_stars_lower_bound`: `prop:online-stars` (Sec. 5.4).

## Formalization Notes

- In `prop:online-lower-bound` (`arXiv:2508.03361v1`, Section 4), the statement asks for a graph
  on even $n \ge 4$ vertices with $3n - 2$ edges, whereas the ladder graph constructed in the proof
  on $n = 2k$ vertices has $(k - 1) + (k - 1) + k = 3(n/2) - 2$ edges. For $n = 4$ and $n = 6$,
  $3n - 2 > \binom{n}{2}$, so no simple graph on $n$ vertices has $3n - 2$ edges. We formalize
  counterexamples for $n = 4, 6$, the sharp ladder statement with $3(n/2) - 2$ edges for all even
  $n \ge 4$, and a supergraph realization with $3n - 2$ edges for all even $n \ge 8$.
-/

public section

namespace Papers.arxiv_2508_03361

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal ProbabilityTheory

/-! ### Measure-theoretic utilities for randomized algorithms -/

/-- Fubini reduction (lower bound): a measurable product event whose `ω`-slices all have
`P`-probability at least `c` has `ν.prod P`-probability at least `c`. -/
theorem measureReal_prod_ge_of_forall {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (ν : Measure Ω₁) [IsProbabilityMeasure ν] (P : Measure Ω₂) [IsProbabilityMeasure P]
    {E : Set (Ω₁ × Ω₂)} (hE : MeasurableSet E) {c : ℝ}
    (hslice : ∀ ω : Ω₁, c ≤ P.real (Prod.mk ω ⁻¹' E)) : c ≤ (ν.prod P).real E := by
  by_cases hc : c ≤ 0
  · exact hc.trans measureReal_nonneg
  · push Not at hc
    have hle : ENNReal.ofReal c ≤ (ν.prod P) E := by
      rw [Measure.prod_apply hE]
      calc ENNReal.ofReal c = ∫⁻ _ : Ω₁, ENNReal.ofReal c ∂ν := by simp
        _ ≤ ∫⁻ ω, P (Prod.mk ω ⁻¹' E) ∂ν := lintegral_mono fun ω ↦ by
            simpa [ofReal_measureReal] using ENNReal.ofReal_le_ofReal (hslice ω)
    have h2 := ENNReal.toReal_mono (measure_ne_top (ν.prod P) E) hle
    rwa [ENNReal.toReal_ofReal (le_of_lt hc)] at h2

/-- Fubini reduction for `HasLaw`: if `f : Ω₁ × Ω₂ → 𝓧` is measurable and every slice `f (ω, ·)`
has law `Q` under `P`, then `f` has law `Q` under `ν.prod P`. -/
theorem hasLaw_prod_of_forall {Ω₁ Ω₂ 𝓧 : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace 𝓧] (ν : Measure Ω₁) [IsProbabilityMeasure ν]
    (P : Measure Ω₂) [IsProbabilityMeasure P] {Q : Measure 𝓧}
    {f : Ω₁ × Ω₂ → 𝓧} (hf : Measurable f)
    (hslice : ∀ ω : Ω₁, HasLaw (fun x ↦ f (ω, x)) Q P) : HasLaw f Q (ν.prod P) := by
  refine ⟨hf.aemeasurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
  have hcongr : ∀ ω : Ω₁, P (Prod.mk ω ⁻¹' (f ⁻¹' s)) = Q s := fun ω ↦ by
    have hm : Measurable (fun x ↦ f (ω, x)) := hf.comp (measurable_const.prodMk measurable_id)
    change P ((fun x ↦ f (ω, x)) ⁻¹' s) = Q s
    rw [← Measure.map_apply hm hs, (hslice ω).map_eq]
  simp [hcongr]

private theorem measurable_eval_countable {Ω K α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {g : Ω → K} (hg : Measurable g) {F : K → Ω → α} (hF : ∀ k, Measurable (F k)) :
    Measurable (fun ω ↦ F (g ω) ω) := fun s _ ↦ by
  have heq : (fun ω ↦ F (g ω) ω) ⁻¹' s = ⋃ k : K, (g ⁻¹' {k} ∩ (F k) ⁻¹' s) := by ext ω; simp
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    (hg (measurableSet_singleton k)).inter (hF k MeasurableSet.of_discrete)

/-- Joint measurability of `(A p.1).pos p.2 t` for a measurable family of online explorers. -/
theorem measurable_onlineExplorer_pos {V Ω : Type*} [Finite V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace Ω]
    (A : Ω → OnlineExplorer V) (hinit : Measurable (fun ω ↦ (A ω).init))
    (hstep : ∀ t H v, Measurable (fun ω ↦ (A ω).step t H v)) (t : ℕ) :
    Measurable (fun p : Ω × TemporalGraph V ↦ (A p.1).pos p.2 t) := by
  induction t with
  | zero => exact hinit.comp measurable_fst
  | succ t ih =>
    have hg : Measurable (fun p : Ω × TemporalGraph V ↦
        ((fun i : Fin (t + 1) ↦ p.2 i.1), (A p.1).pos p.2 t)) :=
      (Measurable.of_eval fun i : Fin (t + 1) ↦
        (measurable_pi_apply i.1).comp measurable_snd).prodMk ih
    exact measurable_eval_countable hg fun k ↦ (hstep t k.1 k.2).comp measurable_fst

/-- Measurability of `{p | (A p.1).oexp p.2 ≤ T}` for a measurable family of online explorers. -/
theorem measurableSet_onlineExplorer_oexp_le {V Ω : Type*} [Finite V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace Ω]
    (A : Ω → OnlineExplorer V) (hinit : Measurable (fun ω ↦ (A ω).init))
    (hstep : ∀ t H v, Measurable (fun ω ↦ (A ω).step t H v)) (T : ℕ) :
    MeasurableSet {p : Ω × TemporalGraph V | (A p.1).oexp p.2 ≤ (T : ℕ∞)} := by
  have heq : {p : Ω × TemporalGraph V | (A p.1).oexp p.2 ≤ (T : ℕ∞)} =
      ⋂ v : V, ⋃ t : Fin (T + 1), {p : Ω × TemporalGraph V | (A p.1).pos p.2 t.1 = v} := by
    ext p
    have hvis : ∀ v : V, v ∈ (A p.1).visitedBy p.2 T ↔ ∃ t ≤ T, (A p.1).pos p.2 t = v :=
      fun _ ↦ Iff.rfl
    simp only [Set.mem_ofPred_eq, OnlineExplorer.oexp_le_natCast_iff, Set.eq_univ_iff_forall,
      hvis, Set.mem_iInter, Set.mem_iUnion]
    exact forall_congr' fun v ↦
      ⟨fun ⟨t, ht, hv⟩ ↦ ⟨⟨t, Nat.lt_succ_of_le ht⟩, hv⟩,
       fun ⟨t, hv⟩ ↦ ⟨t.1, Nat.le_of_lt_succ t.2, hv⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun v ↦ MeasurableSet.iUnion fun t ↦
    measurable_onlineExplorer_pos A hinit hstep t.1 (measurableSet_singleton v)

private theorem measurableSet_oexp_le_det {V : Type*} [Finite V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (A : OnlineExplorer V) (T : ℕ) :
    MeasurableSet {G : TemporalGraph V | A.oexp G ≤ (T : ℕ∞)} :=
  ((measurable_const (a := ())).prodMk measurable_id)
    (measurableSet_onlineExplorer_oexp_le (fun _ : Unit ↦ A) measurable_const
      (fun _ _ _ ↦ measurable_const) T)

private theorem ofReal_le_toENNReal_iff_not_le {x : ℝ} (hx : 0 < x) (e : ℕ∞) :
    ENNReal.ofReal x ≤ ENat.toENNReal e ↔ ¬ (e ≤ ((Nat.ceil x - 1 : ℕ) : ℕ∞)) := by
  cases e with
  | top => simp
  | coe m =>
    have hpos : 1 ≤ Nat.ceil x := Nat.ceil_pos.mpr hx
    simp only [ENat.toENNReal_coe, ENNReal.ofReal_le_iff_le_toReal (ENNReal.natCast_ne_top m),
      ENNReal.toReal_natCast, Nat.cast_le, not_le]
    rw [← Nat.ceil_le]; omega

private theorem ofReal_lt_toENNReal_iff_not_le {x : ℝ} (hx : 0 ≤ x) (e : ℕ∞) :
    ENNReal.ofReal x < ENat.toENNReal e ↔ ¬ (e ≤ ((Nat.floor x : ℕ) : ℕ∞)) := by
  cases e with
  | top => simp [ENNReal.ofReal_lt_top]
  | coe m =>
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [ENat.toENNReal_coe, Nat.cast_le, not_le]
      rw [← ENNReal.ofReal_natCast m,
        ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))]
      exact (Nat.floor_lt hx).symm

/-! ### Part 1: Box-opening algorithms and `Prop:JimmysPrinciple` -/

/-- A deterministic online box-opening algorithm observing `(a_i, b_i)_{i < t}` and outputting
`a_t : α`. -/
structure BoxPlayer (α β : Type*) where
  /-- Decision rule at step `t` given the history `(a_i, b_i)` for `i < t`. -/
  step : (t : ℕ) → (Fin t → α × β) → α

namespace BoxPlayer

/-- Prefix `(a_0, ..., a_{t-1})` of guesses produced by `A` against `b`. -/
def guessPrefix {α β : Type*} (A : BoxPlayer α β) (b : ℕ → β) : (t : ℕ) → (Fin t → α)
  | 0 => Fin.elim0
  | t + 1 =>
    let prev := A.guessPrefix b t
    Fin.snoc prev (A.step t (fun i ↦ (prev i, b i.1)))

/-- Guess `a_t` produced by `A` at step `t` against `b`. -/
def guess {α β : Type*} (A : BoxPlayer α β) (b : ℕ → β) (t : ℕ) : α :=
  A.step t (fun i ↦ (A.guessPrefix b t i, b i.1))

theorem guess_def {α β : Type*} (A : BoxPlayer α β) (b : ℕ → β) (t : ℕ) :
    A.guess b t = A.step t (fun i ↦ (A.guessPrefix b t i, b i.1)) := by rw [guess]

/-- `A.guess b t` depends only on `b 0, ..., b (t - 1)`. -/
theorem guess_congr {α β : Type*} (A : BoxPlayer α β) {b₁ b₂ : ℕ → β} {t : ℕ}
    (h : ∀ s < t, b₁ s = b₂ s) : A.guess b₁ t = A.guess b₂ t := by
  have hpref : ∀ m ≤ t, A.guessPrefix b₁ m = A.guessPrefix b₂ m := fun m ↦ by
    induction m with
    | zero => intro _; funext i; exact Fin.elim0 i
    | succ m ih =>
      intro hm
      have ihm := ih (Nat.le_of_succ_le hm)
      have harg : (fun i : Fin m ↦ (A.guessPrefix b₁ m i, b₁ i.1)) =
          (fun i : Fin m ↦ (A.guessPrefix b₂ m i, b₂ i.1)) := by
        funext i; rw [ihm, h i.1 (lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm))]
      simp only [guessPrefix]; rw [harg, ihm]
  have harg : (fun i : Fin t ↦ (A.guessPrefix b₁ t i, b₁ i.1)) =
      (fun i : Fin t ↦ (A.guessPrefix b₂ t i, b₂ i.1)) := by
    funext i; rw [hpref t le_rfl, h i.1 i.2]
  rw [guess, guess, harg]

/-- Number of hits `∑_{t < T} 1(a_t = emb (b_t))` when boxes embed into `α` via `emb`. -/
def hitsEmb {α β : Type*} [DecidableEq α] (A : BoxPlayer α β) (emb : β → α)
    (b : ℕ → β) (T : ℕ) : ℕ :=
  ((Finset.range T).filter (fun t ↦ A.guess b t = emb (b t))).card

theorem hitsEmb_def {α β : Type*} [DecidableEq α] (A : BoxPlayer α β) (emb : β → α)
    (b : ℕ → β) (T : ℕ) :
    A.hitsEmb emb b T = ((Finset.range T).filter (fun t ↦ A.guess b t = emb (b t))).card := by
  rw [hitsEmb]

/-- Number of hits `∑_{t < T} 1(a_t = b_t)` when guesses and boxes lie in `β`. -/
abbrev hits {β : Type*} [DecidableEq β] (A : BoxPlayer β β) (b : ℕ → β) (T : ℕ) : ℕ :=
  A.hitsEmb id b T

/-- Clamp an `α`-valued box player into `Fin k` while internally simulating `A`. -/
noncomputable def clamp {α : Type*} {k : ℕ} (hk : 0 < k) (emb : Fin k → α)
    (A : BoxPlayer α (Fin k)) : BoxPlayer (Fin k) (Fin k) where
  step t H :=
    let bExt : ℕ → Fin k := fun s ↦ if hs : s < t then (H ⟨s, hs⟩).2 else ⟨0, hk⟩
    let a := A.guess bExt t
    by classical exact if h : ∃ j : Fin k, emb j = a then Classical.choose h else ⟨0, hk⟩

/-- Every hit of `A` against `emb ∘ b` is also a hit of `A.clamp hk emb` against `b`. -/
theorem hitsEmb_le_hits_clamp {α : Type*} [DecidableEq α] {k : ℕ} (hk : 0 < k)
    {emb : Fin k → α} (hemb : Function.Injective emb) (A : BoxPlayer α (Fin k))
    (b : ℕ → Fin k) (T : ℕ) : A.hitsEmb emb b T ≤ (A.clamp hk emb).hits b T := by
  classical
  refine Finset.card_le_card fun t ht ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
  refine ⟨ht.1, ?_⟩
  rw [guess_def]; dsimp only [clamp]
  have hcongr : A.guess (fun s ↦ if hs : s < t then b s else ⟨0, hk⟩) t = A.guess b t :=
    A.guess_congr fun s hs ↦ by simp [hs]
  have hex : ∃ j : Fin k, emb j = A.guess (fun s ↦ if hs : s < t then b s else ⟨0, hk⟩) t :=
    ⟨b t, by rw [hcongr, ht.2]⟩
  simp only [hex, ↓reduceDIte]
  exact hemb ((Classical.choose_spec hex).trans (hcongr.trans ht.2))

end BoxPlayer

/-- Probability `1 / k` as a `unitInterval` element (equal to `0` for `k = 0`). -/
noncomputable def invProb (k : ℕ) : unitInterval :=
  ⟨(k : ℝ)⁻¹, ⟨by positivity, by
    by_cases hk : k = 0
    · simp [hk]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)⟩⟩

@[simp]
theorem invProb_coe (k : ℕ) : ((invProb k : unitInterval) : ℝ) = (k : ℝ)⁻¹ := by rw [invProb]

/-- Infinite i.i.d. uniform probability measure on `ℕ → Fin k`. -/
noncomputable def unifBoxMeasure (k : ℕ) : Measure (ℕ → Fin k) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformOnFinset (Finset.univ : Finset (Fin k)))

theorem unifBoxMeasure_def (k : ℕ) :
    unifBoxMeasure k =
      Measure.infinitePi (fun _ : ℕ ↦ uniformOnFinset (Finset.univ : Finset (Fin k))) := by
  rw [unifBoxMeasure]

theorem isProbabilityMeasure_unifBoxMeasure {k : ℕ} (hk : 0 < k) :
    IsProbabilityMeasure (unifBoxMeasure k) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : IsProbabilityMeasure (uniformOnFinset (Finset.univ : Finset (Fin k))) :=
    isProbabilityMeasure_uniformOnFinset Finset.univ_nonempty
  exact inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

private theorem map_unifBoxMeasure_eq_rstMeasure {V : Type*} {k : ℕ} (hk : 0 < k)
    (f : Fin k → SimpleGraph V) :
    (unifBoxMeasure k).map (fun (b : ℕ → Fin k) (t : ℕ) ↦ f (b t)) =
      rstMeasure ((uniformOnFinset (Finset.univ : Finset (Fin k))).map f) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : IsProbabilityMeasure (uniformOnFinset (Finset.univ : Finset (Fin k))) :=
    isProbabilityMeasure_uniformOnFinset Finset.univ_nonempty
  simpa [unifBoxMeasure, rstMeasure_def] using Measure.infinitePi_map_pi
    (μ := fun _ : ℕ ↦ uniformOnFinset (Finset.univ : Finset (Fin k)))
    (f := fun _ : ℕ ↦ f) (fun _ ↦ measurable_of_countable _)

/-- Joint measurability of `(A p.1).guess p.2 t` for a measurable family of box players. -/
theorem measurable_boxPlayer_guess {α β Ω : Type*}
    [Countable α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    [MeasurableSpace Ω] (A : Ω → BoxPlayer α β)
    (hstep : ∀ t H, Measurable (fun ω ↦ (A ω).step t H)) (t : ℕ) :
    Measurable (fun p : Ω × (ℕ → β) ↦ (A p.1).guess p.2 t) := by
  have hpref : ∀ m : ℕ, Measurable (fun p : Ω × (ℕ → β) ↦ (A p.1).guessPrefix p.2 m) := fun m ↦ by
    induction m with
    | zero => exact Measurable.of_eval fun i ↦ Fin.elim0 i
    | succ m ih =>
      have hg : Measurable (fun p : Ω × (ℕ → β) ↦
          fun i : Fin m ↦ ((A p.1).guessPrefix p.2 m i, p.2 i.1)) :=
        Measurable.of_eval fun i ↦
          ((measurable_pi_apply i).comp ih).prodMk ((measurable_pi_apply i.1).comp measurable_snd)
      have hlast := measurable_eval_countable hg fun H ↦ (hstep m H).comp measurable_fst
      refine Measurable.of_eval fun i ↦ Fin.lastCases
        (by simpa [BoxPlayer.guessPrefix] using hlast)
        (fun j ↦ by simp only [BoxPlayer.guessPrefix, Fin.snoc_castSucc]
                    exact (measurable_pi_apply j).comp ih) i
  have hg : Measurable (fun p : Ω × (ℕ → β) ↦
      fun i : Fin t ↦ ((A p.1).guessPrefix p.2 t i, p.2 i.1)) :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp (hpref t)).prodMk
        ((measurable_pi_apply i.1).comp measurable_snd)
  exact measurable_eval_countable hg fun H ↦ (hstep t H).comp measurable_fst

/-- Joint measurability of `(A p.1).hitsEmb emb p.2 T`. -/
theorem measurable_boxPlayer_hitsEmb {α β Ω : Type*} [DecidableEq α]
    [Countable α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    [MeasurableSpace Ω] (A : Ω → BoxPlayer α β)
    (hstep : ∀ t H, Measurable (fun ω ↦ (A ω).step t H)) (emb : β → α) (T : ℕ) :
    Measurable (fun p : Ω × (ℕ → β) ↦ (A p.1).hitsEmb emb p.2 T) := by
  have heq : (fun p : Ω × (ℕ → β) ↦ (A p.1).hitsEmb emb p.2 T) =
      fun p ↦ ∑ t ∈ Finset.range T, if (A p.1).guess p.2 t = emb (p.2 t) then 1 else 0 := by
    funext p; rw [BoxPlayer.hitsEmb, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum _ fun t _ ↦ ?_
  have hpair := (measurable_boxPlayer_guess A hstep t).prodMk
    ((measurable_of_countable emb).comp ((measurable_pi_apply t).comp measurable_snd))
  exact (measurable_of_countable (fun x : α × α ↦ if x.1 = x.2 then (1 : ℕ) else 0)).comp hpair

private theorem card_hit_pattern {k : ℕ} (hk : 0 < k) (A : BoxPlayer (Fin k) (Fin k)) :
    ∀ (T : ℕ) (α : Fin T → Bool),
      ((Finset.univ : Finset (Fin T → Fin k)).filter (fun x ↦ ∀ i : Fin T,
        decide (A.guess (fun s ↦ if hs : s < T then x ⟨s, hs⟩ else ⟨0, hk⟩) i.1 = x i) = α i)
      ).card = ∏ i : Fin T, (if α i then 1 else k - 1)
  | 0, _ => by simp
  | T + 1, α => by
    let extT (x : Fin T → Fin k) (s : ℕ) : Fin k := if hs : s < T then x ⟨s, hs⟩ else ⟨0, hk⟩
    let extS (x : Fin (T + 1) → Fin k) (s : ℕ) : Fin k :=
      if hs : s < T + 1 then x ⟨s, hs⟩ else ⟨0, hk⟩
    let Sprev := Finset.univ.filter fun y : Fin T → Fin k ↦
      ∀ i : Fin T, decide (A.guess (extT y) i.1 = y i) = α i.castSucc
    let Scurr := Finset.univ.filter fun x : Fin (T + 1) → Fin k ↦
      ∀ i : Fin (T + 1), decide (A.guess (extS x) i.1 = x i) = α i
    let fiber (y : Fin T → Fin k) := Finset.univ.filter fun z : Fin k ↦
      decide (A.guess (extT y) T = z) = α (Fin.last T)
    have hfib : ∀ y, (fiber y).card = if α (Fin.last T) then 1 else k - 1 := fun y ↦ by
      cases hα : α (Fin.last T)
      · have : fiber y = Finset.univ.erase (A.guess (extT y) T) := by
          ext z; simp [fiber, hα, eq_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rfl
      · have : fiber y = {A.guess (extT y) T} := by ext z; simp [fiber, hα, eq_comm]
        rw [this, Finset.card_singleton]; rfl
    have hcInit : ∀ (x : Fin (T + 1) → Fin k) (m : ℕ), m ≤ T →
        A.guess (extT (Fin.init x)) m = A.guess (extS x) m := fun x m hm ↦
      A.guess_congr fun s hs ↦ by
        have hT : s < T := lt_of_lt_of_le hs hm
        have hS : s < T + 1 := Nat.lt_succ_of_lt hT
        simp only [extT, extS, hT, hS, ↓reduceDIte, Fin.init, Fin.castSucc_mk]
    have hbij : Scurr.card = (Sprev.sigma fiber).card := by
      refine Finset.card_bij (fun x _ ↦ ⟨Fin.init x, x (Fin.last T)⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Scurr, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_sigma, Sprev, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun i ↦ by rw [hcInit x i.1 (le_of_lt i.2)]; exact hx i.castSucc,
               by rw [hcInit x T le_rfl]; exact hx (Fin.last T)⟩
      · intro x₁ _ x₂ _ h
        funext i; exact Fin.lastCases (by simpa using congrArg Sigma.snd h)
          (fun j ↦ congrFun (congrArg Sigma.fst h) j) i
      · rintro ⟨y, z⟩ hyz
        simp only [Finset.mem_sigma, Sprev, fiber, Finset.mem_filter, Finset.mem_univ,
          true_and] at hyz
        refine ⟨Fin.snoc y z, ?_, by ext <;> simp⟩
        simp only [Scurr, Finset.mem_filter, Finset.mem_univ, true_and]
        have hc : ∀ m ≤ T, A.guess (extS (Fin.snoc y z)) m = A.guess (extT y) m := fun m hm ↦ by
          rw [← hcInit (Fin.snoc y z) m hm, Fin.init_snoc]
        intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [hc T le_rfl, Fin.snoc_last] using hyz.2
        · simpa [hc j.1 (le_of_lt j.2), Fin.snoc_castSucc] using hyz.1 j
    change Scurr.card = _
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl fun y _ ↦ hfib y, Finset.sum_const,
      smul_eq_mul, card_hit_pattern hk A T (fun i ↦ α i.castSucc), Fin.prod_univ_castSucc, mul_comm]

private theorem unifBoxMeasure_prefix_finset {k : ℕ} (hk : 0 < k) (T : ℕ)
    (S : Finset (Fin T → Fin k)) :
    unifBoxMeasure k {b : ℕ → Fin k | (fun i : Fin T ↦ b i.1) ∈ S} =
      (S.card : ℝ≥0∞) * ((k : ℝ≥0∞)⁻¹) ^ T := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : IsProbabilityMeasure (uniformOnFinset (Finset.univ : Finset (Fin k))) :=
    isProbabilityMeasure_uniformOnFinset Finset.univ_nonempty
  let proj : (ℕ → Fin k) → (Fin T → Fin k) := fun b i ↦ b i.1
  have hmap : (unifBoxMeasure k).map proj =
      Measure.infinitePi (fun _ : Fin T ↦ uniformOnFinset (Finset.univ : Finset (Fin k))) := by
    simpa [unifBoxMeasure, proj] using Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ ↦ uniformOnFinset (Finset.univ : Finset (Fin k)))
      (f := Fin.val) Fin.val_injective
  have hpre : {b : ℕ → Fin k | proj b ∈ S} = proj ⁻¹' (S : Set (Fin T → Fin k)) := rfl
  have hpm : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  rw [hpre, ← Measure.map_apply hpm S.measurableSet, hmap,
    show (S : Set _) = ⋃ x ∈ S, ({x} : Set _) by ext; simp,
    measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
      (fun x _ ↦ measurableSet_singleton x)]
  simp [uniformOnFinset_singleton (Finset.mem_univ _)]

private theorem bernoulliMeasure_invProb_singleton {k : ℕ} (hk : 0 < k) (m : ℕ) :
    Ber((1 : ℕ), 0, invProb k) {m} =
      if m = 1 then (k : ℝ≥0∞)⁻¹
      else if m = 0 then ((k - 1 : ℕ) : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹
      else 0 := by
  by_cases hm1 : m = 1
  · subst hm1
    simp only [↓reduceIte]
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl (by simp),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, invProb_coe,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hk), ENNReal.ofReal_natCast]
  · by_cases hm0 : m = 0
    · subst hm0
      simp only [hm1, ↓reduceIte]
      rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton 0) (by simp) rfl]
      have hsub : 1 - (k : ℝ)⁻¹ = ((k - 1 : ℕ) : ℝ) * (k : ℝ)⁻¹ := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hk), Nat.cast_one]
        have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk); field_simp
      rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
        invProb_coe, hsub, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hk), ENNReal.ofReal_natCast]
    · simp only [hm1, hm0, ↓reduceIte]
      exact bernoulliMeasure_apply_of_notMem_of_notMem _ (measurableSet_singleton m)
        (by simp [Ne.symm hm1]) (by simp [Ne.symm hm0])

/-- **Proposition `Prop:JimmysPrinciple` (indicator independence)**: for deterministic
`A : BoxPlayer (Fin k) (Fin k)` (`0 < k`), the hit indicators `1(a_t = b_t)` (`t < T`) have the
joint product law of `T` i.i.d. `Ber(1/k)` random variables. -/
theorem BoxPlayer.hasLaw_hitIndicators {k : ℕ} (hk : 0 < k) (A : BoxPlayer (Fin k) (Fin k))
    (T : ℕ) :
    HasLaw (fun (b : ℕ → Fin k) (i : Fin T) ↦ if A.guess b i.1 = b i.1 then (1 : ℕ) else 0)
      (Measure.pi fun _ : Fin T ↦ Ber((1 : ℕ), 0, invProb k)) (unifBoxMeasure k) := by
  let X : (ℕ → Fin k) → (Fin T → ℕ) := fun b i ↦ if A.guess b i.1 = b i.1 then 1 else 0
  have hX_meas : Measurable X := Measurable.of_eval fun i ↦
    (measurable_of_countable (fun p : Fin k × Fin k ↦ if p.1 = p.2 then (1 : ℕ) else 0)).comp
      (((measurable_boxPlayer_guess (fun _ : Unit ↦ A) (fun _ _ ↦ measurable_const) i.1).comp
        ((measurable_const (a := ())).prodMk measurable_id)).prodMk (measurable_pi_apply i.1))
  refine ⟨hX_meas.aemeasurable, Measure.ext_of_singleton fun y ↦ ?_⟩
  rw [Measure.map_apply hX_meas (measurableSet_singleton y), ← Measure.infinitePi_eq_pi,
    Measure.infinitePi_singleton_of_fintype]
  by_cases h01 : ∀ i : Fin T, y i = 0 ∨ y i = 1
  · let α : Fin T → Bool := fun i ↦ decide (y i = 1)
    let S : Finset (Fin T → Fin k) := Finset.univ.filter fun x ↦ ∀ i : Fin T,
      decide (A.guess (fun s ↦ if hs : s < T then x ⟨s, hs⟩ else ⟨0, hk⟩) i.1 = x i) = α i
    have hpre : X ⁻¹' {y} = {b : ℕ → Fin k | (fun i : Fin T ↦ b i.1) ∈ S} := by
      ext b
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, S, Finset.mem_filter,
        Finset.mem_univ, true_and, funext_iff]
      refine forall_congr' fun i ↦ ?_
      rw [A.guess_congr (b₂ := b) fun s hs ↦ by simp [lt_trans hs i.2]]
      rcases h01 i with h | h <;> simp [X, α, h]
    rw [hpre, unifBoxMeasure_prefix_finset hk T S, card_hit_pattern hk A T α,
      show ((k : ℝ≥0∞)⁻¹) ^ T = ∏ _ : Fin T, (k : ℝ≥0∞)⁻¹ by simp,
      Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [bernoulliMeasure_invProb_singleton hk (y i)]
    rcases h01 i with h | h <;> simp [α, h]
  · push Not at h01
    rcases h01 with ⟨i₀, hy0, hy1⟩
    have hempty : X ⁻¹' {y} = ∅ := by
      ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hXy; have hi := congrFun hXy i₀; dsimp only [X] at hi
      split_ifs at hi
      · exact hy1 hi.symm
      · exact hy0 hi.symm
    have hz : Ber((1 : ℕ), 0, invProb k) {y i₀} = 0 := by
      rw [bernoulliMeasure_invProb_singleton hk (y i₀)]; simp [hy0, hy1]
    rw [hempty, measure_empty, Finset.prod_eq_zero (Finset.mem_univ i₀) hz]

/-- **Proposition `Prop:JimmysPrinciple` (deterministic exact law)**: `A.hits · T` has exact
distribution `Bin(T, 1/k)`. -/
theorem BoxPlayer.hasLaw_hits_binomial {k : ℕ} (hk : 0 < k) (A : BoxPlayer (Fin k) (Fin k))
    (T : ℕ) : HasLaw (fun b : ℕ → Fin k ↦ A.hits b T) Bin(T, invProb k) (unifBoxMeasure k) := by
  have hsum := (hasLaw_sum_pi_bernoulliMeasure (Fin T) (invProb k)).fun_comp
    (A.hasLaw_hitIndicators hk T)
  rw [Fintype.card_fin] at hsum
  have heq : (fun b : ℕ → Fin k ↦ ∑ i : Fin T, if A.guess b i.1 = b i.1 then (1 : ℕ) else 0) =
      fun b ↦ A.hits b T := by
    funext b; rw [BoxPlayer.hits, BoxPlayer.hitsEmb_def, Finset.card_filter,
      Fin.sum_univ_eq_sum_range (fun t ↦ if A.guess b t = b t then (1 : ℕ) else 0) T]; rfl
  rwa [heq] at hsum

/-- **Proposition `Prop:JimmysPrinciple` (deterministic stochastic dominance)**: `A.hitsEmb emb · T`
is stochastically dominated by `Bin(T, 1/k)`. -/
theorem BoxPlayer.stochDom_hitsEmb_binomial {α : Type*} [DecidableEq α]
    {k : ℕ} (hk : 0 < k) {emb : Fin k → α} (hemb : Function.Injective emb)
    (A : BoxPlayer α (Fin k)) (T : ℕ) :
    StochDom Bin(T, invProb k) (Nat.cast : ℕ → ℝ) (unifBoxMeasure k)
      (fun b ↦ (A.hitsEmb emb b T : ℝ)) := fun x ↦ by
  have := isProbabilityMeasure_unifBoxMeasure hk
  calc (unifBoxMeasure k).real {b | x ≤ (A.hitsEmb emb b T : ℝ)}
      ≤ (unifBoxMeasure k).real {b | x ≤ ((A.clamp hk emb).hits b T : ℝ)} :=
        measureReal_mono fun b hb ↦ by
          simp only [Set.mem_ofPred_eq] at hb ⊢
          exact hb.trans (Nat.cast_le.mpr (A.hitsEmb_le_hits_clamp hk hemb b T))
    _ = Bin(T, invProb k).real {m : ℕ | x ≤ (m : ℝ)} :=
        ((A.clamp hk emb).hasLaw_hits_binomial hk T).measureReal_eq
          (p := fun m : ℕ ↦ x ≤ (m : ℝ)) MeasurableSet.of_discrete

/-- **Proposition `Prop:JimmysPrinciple` (randomized exact law)**: for any randomized box-opening
algorithm `(Ω, ν, A)` taking values in `Fin k` (`0 < k`), `(A ω).hits b T` has distribution
`Bin(T, 1/k)` under `ν.prod (unifBoxMeasure k)`. -/
theorem hasLaw_hits_binomial {k : ℕ} (hk : 0 < k)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : Ω → BoxPlayer (Fin k) (Fin k))
    (hstep : ∀ t H, Measurable (fun ω ↦ (A ω).step t H)) (T : ℕ) :
    HasLaw (fun p : Ω × (ℕ → Fin k) ↦ (A p.1).hits p.2 T) Bin(T, invProb k)
      (ν.prod (unifBoxMeasure k)) := by
  have := isProbabilityMeasure_unifBoxMeasure hk
  exact hasLaw_prod_of_forall ν (unifBoxMeasure k)
    (measurable_boxPlayer_hitsEmb A hstep id T) fun ω ↦ (A ω).hasLaw_hits_binomial hk T

/-- **Proposition `Prop:JimmysPrinciple` (randomized stochastic dominance)**: for any randomized
algorithm `(Ω, ν, A)` outputting values in a countable discrete type `α` and injective
`emb : Fin k → α` (`0 < k`), `(A ω).hitsEmb emb b T` is stochastically dominated by `Bin(T, 1/k)`.
-/
theorem stochDom_hitsEmb_binomial {α : Type*} [DecidableEq α]
    [Countable α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {k : ℕ} (hk : 0 < k) {emb : Fin k → α} (hemb : Function.Injective emb)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : Ω → BoxPlayer α (Fin k))
    (hstep : ∀ t H, Measurable (fun ω ↦ (A ω).step t H)) (T : ℕ) :
    StochDom Bin(T, invProb k) (Nat.cast : ℕ → ℝ) (ν.prod (unifBoxMeasure k))
      (fun p ↦ ((A p.1).hitsEmb emb p.2 T : ℝ)) := fun x ↦ by
  have := isProbabilityMeasure_unifBoxMeasure hk
  let E : Set (Ω × (ℕ → Fin k)) := {p | x ≤ ((A p.1).hitsEmb emb p.2 T : ℝ)}
  have hE : MeasurableSet E := measurable_boxPlayer_hitsEmb A hstep emb T
    (MeasurableSet.of_discrete (s := {m : ℕ | x ≤ (m : ℝ)}))
  have hle : (ν.prod (unifBoxMeasure k)) E ≤
      ENNReal.ofReal (Bin(T, invProb k).real {m : ℕ | x ≤ (m : ℝ)}) := by
    rw [Measure.prod_apply hE]
    calc ∫⁻ ω, unifBoxMeasure k (Prod.mk ω ⁻¹' E) ∂ν
        ≤ ∫⁻ _ : Ω, ENNReal.ofReal (Bin(T, invProb k).real {m : ℕ | x ≤ (m : ℝ)}) ∂ν :=
          lintegral_mono fun ω ↦ by
            have h1 := ENNReal.ofReal_le_ofReal ((A ω).stochDom_hitsEmb_binomial hk hemb T x)
            rwa [ofReal_measureReal] at h1
      _ = ENNReal.ofReal (Bin(T, invProb k).real {m : ℕ | x ≤ (m : ℝ)}) := by simp
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal measureReal_nonneg] at h2

/-- **Proposition `Prop:JimmysPrinciple` (`S ⊆ ℕ` specialization)**: for any subset `S ⊆ ℕ` and
randomized algorithm `(Ω, ν, A)` outputting `a_t ∈ S`, `∑_{t < T} 1(a_t = b_t + 1)` (identifying
`[k] = {1, ..., k} ⊆ ℕ`) is stochastically dominated by `Bin(T, 1/k)`. -/
theorem jimmysPrinciple_subset_nat {k : ℕ} (hk : 0 < k) (S : Set ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : Ω → BoxPlayer S (Fin k))
    (hstep : ∀ t H, Measurable (fun ω ↦ (A ω).step t H)) (T : ℕ) :
    StochDom Bin(T, invProb k) (Nat.cast : ℕ → ℝ) (ν.prod (unifBoxMeasure k))
      (fun p ↦ (((Finset.range T).filter (fun t ↦ ((A p.1).guess p.2 t).1 = (p.2 t).1 + 1)).card :
        ℝ)) := by
  let lift (B : BoxPlayer S (Fin k)) : BoxPlayer ℕ (Fin k) :=
    ⟨fun t H ↦ (B.guess (fun s ↦ if hs : s < t then (H ⟨s, hs⟩).2 else ⟨0, hk⟩) t).1⟩
  have hstep' : ∀ t H, Measurable (fun ω ↦ (lift (A ω)).step t H) := fun t H ↦
    (measurable_of_countable Subtype.val).comp
      ((measurable_boxPlayer_guess A hstep t).comp (measurable_id.prodMk measurable_const))
  have hsd := stochDom_hitsEmb_binomial hk (fun _ _ h ↦ Fin.ext (Nat.succ.inj h)) ν
    (fun ω ↦ lift (A ω)) hstep' T
  have heq : (fun p : Ω × (ℕ → Fin k) ↦
        (((Finset.range T).filter (fun t ↦ ((A p.1).guess p.2 t).1 = (p.2 t).1 + 1)).card : ℝ)) =
      fun p ↦ ((lift (A p.1)).hitsEmb (fun j : Fin k ↦ j.1 + 1) p.2 T : ℝ) := by
    funext p
    have hg : ∀ t, (lift (A p.1)).guess p.2 t = ((A p.1).guess p.2 t).1 := fun t ↦
      congrArg Subtype.val ((A p.1).guess_congr fun s hs ↦ by simp [hs])
    simp [BoxPlayer.hitsEmb, hg]
  rwa [heq]

/-- Geometric zero-hits corollary of `Prop:JimmysPrinciple`: the probability of achieving no hits
in `T` steps is `(1 - 1 / k) ^ T`. -/
theorem measureReal_hits_eq_zero {k : ℕ} (hk : 0 < k) (A : BoxPlayer (Fin k) (Fin k)) (T : ℕ) :
    (unifBoxMeasure k).real {b : ℕ → Fin k | ∀ t < T, A.guess b t ≠ b t} =
      (1 - 1 / (k : ℝ)) ^ T := by
  have hset : {b : ℕ → Fin k | ∀ t < T, A.guess b t ≠ b t} = {b | A.hits b T = 0} := by
    ext b; simp [BoxPlayer.hits, BoxPlayer.hitsEmb, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rw [hset]
  simpa [one_div, ProbabilityTheory.binomial_real_zero] using
    (A.hasLaw_hits_binomial hk T).measureReal_eq (p := fun m ↦ m = 0) MeasurableSet.of_discrete

/-! ### Part 2: Ladder online lower bound (`prop:online-lower-bound`) and erratum -/

private theorem ncard_edgeSet_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard ≤ n.choose 2 := by
  classical
  calc G.edgeSet.ncard ≤ (⊤ : SimpleGraph (Fin n)).edgeSet.ncard :=
        Set.ncard_le_ncard (SimpleGraph.edgeSet_mono le_top) (Set.toFinite _)
    _ = n.choose 2 := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Counterexample for `n = 4` to the `$3n - 2$` edge count in `prop:online-lower-bound`: no simple
graph on `Fin 4` has `3 * 4 - 2 = 10` edges (since `4.choose 2 = 6`). -/
theorem not_exists_simpleGraph_three_mul_sub_two_edges_four :
    ¬ ∃ G : SimpleGraph (Fin 4), G.edgeSet.ncard = 3 * 4 - 2 := by
  rintro ⟨G, hG⟩; have := ncard_edgeSet_le_choose_two G
  have : (4 : ℕ).choose 2 = 6 := by decide
  omega

/-- Counterexample for `n = 6` to the `$3n - 2$` edge count in `prop:online-lower-bound`: no simple
graph on `Fin 6` has `3 * 6 - 2 = 16` edges (since `6.choose 2 = 15`). -/
theorem not_exists_simpleGraph_three_mul_sub_two_edges_six :
    ¬ ∃ G : SimpleGraph (Fin 6), G.edgeSet.ncard = 3 * 6 - 2 := by
  rintro ⟨G, hG⟩; have := ncard_edgeSet_le_choose_two G
  have : (6 : ℕ).choose 2 = 15 := by decide
  omega

private def railEdge (k : ℕ) : Bool × Fin (k - 1) → Sym2 (Fin (2 * k))
  | (true, j) => s((⟨k + j.1, by omega⟩ : Fin (2 * k)), ⟨k + j.1 + 1, by omega⟩)
  | (false, j) => s((⟨j.1, by omega⟩ : Fin (2 * k)), ⟨j.1 + 1, by omega⟩)

private def rungEdge (k : ℕ) (i : Fin k) : Sym2 (Fin (2 * k)) :=
  s((⟨i.1, by omega⟩ : Fin (2 * k)), ⟨k + i.1, by omega⟩)

/-- The `2k`-vertex ladder graph consisting of two `k`-vertex paths `{0, ..., k - 1}` and
`{k, ..., 2k - 1}` joined by `k` rungs `(i, k + i)`. -/
def ladderGraph (k : ℕ) : SimpleGraph (Fin (2 * k)) :=
  SimpleGraph.fromEdgeSet
    (((Finset.univ.image (railEdge k) ∪ Finset.univ.image (rungEdge k) : Finset _) : Set _))

/-- The spanning tree `T_i` of `ladderGraph k` consisting of both `k`-vertex rails together with
the single bridge between `i` and `k + i`. -/
def ladderTree (k : ℕ) (i : Fin k) : SimpleGraph (Fin (2 * k)) :=
  SimpleGraph.fromEdgeSet
    ((insert (rungEdge k i) (Finset.univ.image (railEdge k)) : Finset _) : Set _)

theorem ladderTree_le_ladderGraph (k : ℕ) (i : Fin k) : ladderTree k i ≤ ladderGraph k := by
  refine SimpleGraph.fromEdgeSet_mono fun e he ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at he ⊢
  exact he.elim (fun h ↦ Or.inr ⟨i, h.symm⟩) Or.inl

private theorem railEdge_injective (k : ℕ) : Function.Injective (railEdge k) := by
  rintro ⟨b₁, a⟩ ⟨b₂, b⟩ h
  cases b₁ <;> cases b₂ <;> simp only [railEdge, Sym2.eq_iff, Fin.ext_iff] at h
  · rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Prod.ext rfl (Fin.ext h1)
    · omega
  · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  · rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hab : a = b := Fin.ext (by omega); exact Prod.ext rfl hab
    · omega

private theorem rungEdge_injective (k : ℕ) : Function.Injective (rungEdge k) := by
  intro a b h; simp only [rungEdge, Sym2.eq_iff, Fin.ext_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Fin.ext h1
  · omega

private theorem rungEdge_notMem_rails (k : ℕ) (i : Fin k) :
    rungEdge k i ∉ Finset.univ.image (railEdge k) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  rintro ⟨b, j⟩ h
  cases b <;> simp only [railEdge, rungEdge, Sym2.eq_iff, Fin.ext_iff] at h <;>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private theorem not_isDiag_railEdge (k : ℕ) (p : Bool × Fin (k - 1)) : ¬ (railEdge k p).IsDiag := by
  rcases p with ⟨b, j⟩; cases b <;> simp [railEdge, Fin.ext_iff]

private theorem not_isDiag_rungEdge (k : ℕ) (i : Fin k) : ¬ (rungEdge k i).IsDiag := by
  have hk : 0 < k := Fin.pos i
  simp [rungEdge, Fin.ext_iff]; omega

theorem ladderTree_connected (k : ℕ) (i : Fin k) : (ladderTree k i).Connected := by
  have hk : 0 < k := Fin.pos i
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  have htop : ∀ (m : ℕ) (hm : m < k), (ladderTree k i).Reachable ⟨0, by omega⟩ ⟨m, by omega⟩ := by
    intro m; induction m with
    | zero => intro _; exact Reachable.refl _
    | succ m ih =>
      intro hm
      refine (ih (by omega)).trans (Adj.reachable ?_)
      rw [ladderTree, SimpleGraph.fromEdgeSet_adj]
      simp only [Finset.mem_coe, Finset.mem_insert]
      refine ⟨Or.inr (Finset.mem_image.mpr ⟨(false, ⟨m, by omega⟩), Finset.mem_univ _, rfl⟩),
        fun h ↦ by simp [Fin.ext_iff] at h⟩
  have hbot : ∀ (m : ℕ) (hm : m < k),
      (ladderTree k i).Reachable ⟨k, by omega⟩ ⟨k + m, by omega⟩ := by
    intro m; induction m with
    | zero => intro _; exact Reachable.refl _
    | succ m ih =>
      intro hm
      refine (ih (by omega)).trans (Adj.reachable ?_)
      rw [ladderTree, SimpleGraph.fromEdgeSet_adj]
      simp only [Finset.mem_coe, Finset.mem_insert]
      refine ⟨Or.inr (Finset.mem_image.mpr ⟨(true, ⟨m, by omega⟩), Finset.mem_univ _, ?_⟩),
        fun h ↦ by simp [Fin.ext_iff] at h⟩
      simp [railEdge, Nat.add_assoc]
  have hbr : (ladderTree k i).Reachable ⟨0, by omega⟩ ⟨k, by omega⟩ := by
    have hadj : (ladderTree k i).Adj ⟨i.1, by omega⟩ ⟨k + i.1, by omega⟩ := by
      rw [ladderTree, SimpleGraph.fromEdgeSet_adj]
      simp only [Finset.mem_coe, Finset.mem_insert]
      exact ⟨Or.inl rfl, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩
    exact (htop i.1 i.2).trans ((Adj.reachable hadj).trans (hbot i.1 i.2).symm)
  have hall : ∀ v : Fin (2 * k), (ladderTree k i).Reachable ⟨0, by omega⟩ v := fun v ↦ by
    by_cases hv : v.1 < k
    · exact htop v.1 hv
    · have hv_eq : (⟨k + (v.1 - k), by omega⟩ : Fin (2 * k)) = v := Fin.ext (by dsimp; omega)
      exact hbr.trans (hv_eq ▸ hbot (v.1 - k) (by omega))
  exact SimpleGraph.Connected.mk fun u v ↦ (hall u).symm.trans (hall v)

theorem ladderTree_isTree (k : ℕ) (i : Fin k) : (ladderTree k i).IsTree := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Fin.pos i)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨ladderTree_connected k i, ?_⟩
  have hedge : (ladderTree k i).edgeSet =
      ((insert (rungEdge k i) (Finset.univ.image (railEdge k)) : Finset _) : Set _) := by
    rw [ladderTree, SimpleGraph.edgeSet_fromEdgeSet, Disjoint.sdiff_eq_left]
    refine Set.disjoint_left.mpr fun e he ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with rfl | ⟨p, rfl⟩
    · exact not_isDiag_rungEdge k i
    · exact not_isDiag_railEdge k p
  rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_insert_of_notMem (rungEdge_notMem_rails k i),
    Finset.card_image_of_injective _ (railEdge_injective k), Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

theorem ladderGraph_ncard_edgeSet {k : ℕ} (hk : 1 ≤ k) :
    (ladderGraph k).edgeSet.ncard = 3 * k - 2 := by
  have hedge : (ladderGraph k).edgeSet =
      ((Finset.univ.image (railEdge k) ∪ Finset.univ.image (rungEdge k) : Finset _) : Set _) := by
    rw [ladderGraph, SimpleGraph.edgeSet_fromEdgeSet, Disjoint.sdiff_eq_left]
    refine Set.disjoint_left.mpr fun e he ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with ⟨p, rfl⟩ | ⟨i, rfl⟩
    · exact not_isDiag_railEdge k p
    · exact not_isDiag_rungEdge k i
  have hdisj : Disjoint (Finset.univ.image (railEdge k)) (Finset.univ.image (rungEdge k)) :=
    Finset.disjoint_right.mpr fun e he ↦ by
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact rungEdge_notMem_rails k i
  rw [hedge, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (railEdge_injective k),
    Finset.card_image_of_injective _ (rungEdge_injective k),
    Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin]
  omega

theorem ladderGraph_connected {k : ℕ} (hk : 1 ≤ k) : (ladderGraph k).Connected :=
  (ladderTree_connected k ⟨0, hk⟩).mono (ladderTree_le_ladderGraph k ⟨0, hk⟩)

private def ladderBoxPlayer {k : ℕ} (hk : 0 < k) (A : OnlineExplorer (Fin (2 * k))) :
    BoxPlayer (Fin k) (Fin k) where
  step t H :=
    let G : TemporalGraph (Fin (2 * k)) :=
      fun s ↦ ladderTree k (if hs : s < t then (H ⟨s, hs⟩).2 else ⟨0, hk⟩)
    ⟨(A.pos G t).1 % k, Nat.mod_lt _ hk⟩

private theorem ladder_exists_hit_of_oexp_le {k : ℕ} (hk : 0 < k)
    (A : OnlineExplorer (Fin (2 * k))) (b : ℕ → Fin k) {T : ℕ}
    (hle : A.oexp (fun t ↦ ladderTree k (b t)) ≤ (T : ℕ∞)) :
    ∃ t < T, (ladderBoxPlayer hk A).guess b t = b t := by
  let G : TemporalGraph (Fin (2 * k)) := fun t ↦ ladderTree k (b t)
  have hvis : A.visitedBy G T = Set.univ := (A.oexp_le_natCast_iff G T).mp hle
  let side (v : Fin (2 * k)) : Bool := decide (v.1 < k)
  have hex_opp : ∃ w : Fin (2 * k), side w ≠ side (A.pos G 0) := by
    by_cases h0 : (A.pos G 0).1 < k
    · exact ⟨⟨k, by omega⟩, by simp only [side, h0, lt_irrefl, decide_false, decide_true]; decide⟩
    · exact ⟨⟨0, by omega⟩, by simp only [side, h0, hk, decide_false, decide_true]; decide⟩
  rcases hex_opp with ⟨w, hw⟩
  have hw_vis : w ∈ A.visitedBy G T := by rw [hvis]; exact Set.mem_univ w
  rcases hw_vis with ⟨s, hsT, hs_eq⟩
  have hcross : ∀ m : ℕ, side (A.pos G m) ≠ side (A.pos G 0) →
      ∃ t < m, side (A.pos G (t + 1)) ≠ side (A.pos G t) := fun m ↦ by
    induction m with
    | zero => intro h; exact absurd rfl h
    | succ m ih =>
      intro hm
      by_cases hprev : side (A.pos G m) = side (A.pos G 0)
      · exact ⟨m, Nat.lt_succ_self m, hprev.symm ▸ hm⟩
      · rcases ih hprev with ⟨t, htm, ht⟩; exact ⟨t, Nat.lt_succ_of_lt htm, ht⟩
  rcases hcross s (hs_eq.symm ▸ hw) with ⟨t, hts, ht_side⟩
  refine ⟨t, lt_of_lt_of_le hts hsT, ?_⟩
  have hadj : (ladderTree k (b t)).Adj (A.pos G t) (A.pos G (t + 1)) :=
    (A.pos_step_valid G t).resolve_left fun h ↦ ht_side (congrArg side h)
  rw [ladderTree, SimpleGraph.fromEdgeSet_adj] at hadj
  have hmem := hadj.1
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  have hrung : s(A.pos G t, A.pos G (t + 1)) = rungEdge k (b t) := by
    rcases hmem with h | ⟨⟨rb, j⟩, hj⟩
    · exact h
    · exfalso; apply ht_side
      cases rb <;> simp only [railEdge, Sym2.eq_iff, Fin.ext_iff] at hj <;>
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [side, show (A.pos G t).1 < k by omega, show (A.pos G (t + 1)).1 < k by omega]
      · simp only [side, show (A.pos G t).1 < k by omega, show (A.pos G (t + 1)).1 < k by omega]
      · simp only [side, show ¬ (A.pos G t).1 < k by omega,
          show ¬ (A.pos G (t + 1)).1 < k by omega]
      · simp only [side, show ¬ (A.pos G t).1 < k by omega,
          show ¬ (A.pos G (t + 1)).1 < k by omega]
  simp only [rungEdge, Sym2.eq_iff, Fin.ext_iff] at hrung
  have hmod : (A.pos G t).1 % k = (b t).1 := by
    rcases hrung with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1, Nat.mod_eq_of_lt (b t).2]
    · rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (b t).2]
  have hcongr := A.pos_congr (t := t)
    (G₁ := fun s ↦ ladderTree k (if hs : s < t then b s else ⟨0, hk⟩))
    (G₂ := G) fun s hs ↦ by simp [G, hs]
  apply Fin.ext; rw [BoxPlayer.guess_def]; dsimp only [ladderBoxPlayer]; rw [hcongr, hmod]

/-- **Proposition `prop:online-lower-bound` (repaired ladder statement)**: for any even `n ≥ 4` and
`q ∈ (0, 1)`, there exists a connected simple graph `G` on `Fin n` with `3 * (n / 2) - 2` edges
(the ladder graph) and a probability measure `μ` supported on spanning trees of `G` such that any
randomized online exploration algorithm `(Ω, ν, A)` satisfies
`ℙ[Oexp_A(G) ≥ n * ln(1 / q) / 4] ≥ q`. -/
theorem online_lower_bound_ladder.{u} {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (G : SimpleGraph (Fin n)) (μ : Measure (SimpleGraph (Fin n))),
      G.Connected ∧ G.edgeSet.ncard = 3 * (n / 2) - 2 ∧
      IsProbabilityMeasure μ ∧
      μ {T : SimpleGraph (Fin n) | T ≤ G ∧ T.IsTree}ᶜ = 0 ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
        (A : Ω → OnlineExplorer (Fin n)),
        Measurable (fun ω ↦ (A ω).init) →
        (∀ t H v, Measurable (fun ω ↦ (A ω).step t H v)) →
        (ν.prod (rstMeasure μ)).real
          {p | ENNReal.ofReal ((n : ℝ) * Real.log (1 / q) / 4) ≤
            ENat.toENNReal ((A p.1).oexp p.2)} ≥ q := by
  rcases hn_even with ⟨k, hk_eq⟩
  have h2k : n = 2 * k := by omega
  subst h2k
  have hk2 : 2 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hk1 : 1 ≤ k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have : IsProbabilityMeasure (uniformOnFinset (Finset.univ : Finset (Fin k))) :=
    isProbabilityMeasure_uniformOnFinset Finset.univ_nonempty
  have := isProbabilityMeasure_unifBoxMeasure hk0
  let μ := (uniformOnFinset (Finset.univ : Finset (Fin k))).map (ladderTree k)
  have hprob_μ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hsupp : μ {T : SimpleGraph (Fin (2 * k)) | T ≤ ladderGraph k ∧ T.IsTree}ᶜ = 0 := by
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    have : (ladderTree k) ⁻¹' {T | T ≤ ladderGraph k ∧ T.IsTree}ᶜ = ∅ := by
      ext i; simp [ladderTree_le_ladderGraph k i, ladderTree_isTree k i]
    rw [this, measure_empty]
  refine ⟨ladderGraph k, μ, ladderGraph_connected hk1,
    by simpa [Nat.mul_div_right k (by decide : 0 < 2)] using ladderGraph_ncard_edgeSet hk1,
    hprob_μ, hsupp, ?_⟩
  intro Ω _ ν _ A hinit hstep
  let lam : ℝ := ((2 * k : ℕ) : ℝ) * Real.log (1 / q) / 4
  have hlog_pos : 0 < Real.log (1 / q) := Real.log_pos (one_lt_one_div hq.1 hq.2)
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  let T : ℕ := Nat.ceil lam - 1
  have hE_eq : {p : Ω × TemporalGraph (Fin (2 * k)) |
      ENNReal.ofReal lam ≤ ENat.toENNReal ((A p.1).oexp p.2)} =
      {p | (A p.1).oexp p.2 ≤ (T : ℕ∞)}ᶜ := by
    ext p; exact ofReal_le_toENNReal_iff_not_le hlam_pos ((A p.1).oexp p.2)
  have hE_meas : MeasurableSet {p : Ω × TemporalGraph (Fin (2 * k)) |
      ENNReal.ofReal lam ≤ ENat.toENNReal ((A p.1).oexp p.2)} :=
    hE_eq ▸ (measurableSet_onlineExplorer_oexp_le A hinit hstep T).compl
  refine measureReal_prod_ge_of_forall ν (rstMeasure μ) hE_meas fun ω ↦ ?_
  let A₀ := A ω
  let ladderTG : (ℕ → Fin k) → TemporalGraph (Fin (2 * k)) := fun b t ↦ ladderTree k (b t)
  have hladder_meas : Measurable ladderTG := Measurable.of_eval fun t ↦
    (measurable_of_countable (ladderTree k)).comp (measurable_pi_apply t)
  have hmap : (unifBoxMeasure k).map ladderTG = rstMeasure μ :=
    map_unifBoxMeasure_eq_rstMeasure hk0 (ladderTree k)
  have hreal_eq : (rstMeasure μ).real (Prod.mk ω ⁻¹'
      {p | ENNReal.ofReal lam ≤ ENat.toENNReal ((A p.1).oexp p.2)}) =
      (unifBoxMeasure k).real {b | ¬ (A₀.oexp (ladderTG b) ≤ (T : ℕ∞))} := by
    change (rstMeasure μ).real {G | ENNReal.ofReal lam ≤ ENat.toENNReal (A₀.oexp G)} = _
    have hsm : MeasurableSet {G | ENNReal.ofReal lam ≤ ENat.toENNReal (A₀.oexp G)} :=
      ((measurable_const (a := ω)).prodMk measurable_id) hE_meas
    rw [Measure.real, Measure.real, ← hmap, Measure.map_apply hladder_meas hsm]
    congr 2; ext b; exact ofReal_le_toENNReal_iff_not_le hlam_pos (A₀.oexp (ladderTG b))
  rw [hreal_eq]
  have hgeom : (1 - 1 / (k : ℝ)) ^ T ≤
      (unifBoxMeasure k).real {b | ¬ (A₀.oexp (ladderTG b) ≤ (T : ℕ∞))} := by
    rw [← measureReal_hits_eq_zero hk0 (ladderBoxPlayer hk0 A₀) T]
    refine measureReal_mono fun b hb hle ↦ ?_
    rcases ladder_exists_hit_of_oexp_le hk0 A₀ b hle with ⟨t, htT, hhit⟩
    exact hb t htT hhit
  refine le_trans ?_ hgeom
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hbase_pos : 0 < 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk_ge2; linarith
  have hlog_neg : Real.log (1 - 1 / (k : ℝ)) ≤ 0 := by
    have : 0 < 1 / (k : ℝ) := by positivity
    exact Real.log_nonpos (le_of_lt hbase_pos) (by linarith)
  have hT_lt : (T : ℝ) < lam :=
    Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr hlam_pos) zero_lt_one)
  have hlog_lb : -2 / (k : ℝ) ≤ Real.log (1 - 1 / (k : ℝ)) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hbase_pos)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hrew : 1 - (1 - 1 / (k : ℝ))⁻¹ = -1 / ((k : ℝ) - 1) := by field_simp; ring
    rw [hrew, div_le_div_iff₀ hk_pos hk1_pos]; linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm, ← Real.exp_log hq.1]
  refine Real.exp_le_exp.mpr ?_
  have hlam_eq : lam * (-2 / (k : ℝ)) = Real.log q := by
    dsimp only [lam]; push_cast; rw [one_div, Real.log_inv]; field_simp; ring
  calc Real.log q = lam * (-2 / (k : ℝ)) := hlam_eq.symm
    _ ≤ lam * Real.log (1 - 1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hlog_lb (le_of_lt hlam_pos)
    _ ≤ (T : ℝ) * Real.log (1 - 1 / (k : ℝ)) :=
        mul_le_mul_of_nonpos_right (le_of_lt hT_lt) hlog_neg

/-- Realization for even `n ≥ 8`: adding `3 * (n / 2)` extra edges to the ladder yields a
connected graph on `Fin n` with literally `3 * n - 2` edges carrying the same spanning-tree
distribution and online lower bound. -/
theorem online_lower_bound_exact_edges_of_ge_eight.{u} {n : ℕ} (hn_even : Even n) (hn8 : 8 ≤ n)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (G : SimpleGraph (Fin n)) (μ : Measure (SimpleGraph (Fin n))),
      G.Connected ∧ G.edgeSet.ncard = 3 * n - 2 ∧
      IsProbabilityMeasure μ ∧
      μ {T : SimpleGraph (Fin n) | T ≤ G ∧ T.IsTree}ᶜ = 0 ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
        (A : Ω → OnlineExplorer (Fin n)),
        Measurable (fun ω ↦ (A ω).init) →
        (∀ t H v, Measurable (fun ω ↦ (A ω).step t H v)) →
        (ν.prod (rstMeasure μ)).real
          {p | ENNReal.ofReal ((n : ℝ) * Real.log (1 / q) / 4) ≤
            ENat.toENNReal ((A p.1).oexp p.2)} ≥ q := by
  classical
  rcases online_lower_bound_ladder.{u} hn_even (by omega) hq with
    ⟨G₀, μ, hconn₀, hcard₀, hprob, hsupp₀, hbound⟩
  let topE := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hsub : G₀.edgeFinset ⊆ topE := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono le_top (SimpleGraph.mem_edgeFinset.mp he))
  have hG0_card : G₀.edgeFinset.card = 3 * (n / 2) - 2 := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]; exact hcard₀
  have hchoose : 3 * n - 2 ≤ n.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have h1 : n * (n - 1) + n = n * n := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    have h2 : (3 * n - 2) * 2 + 4 = 6 * n := by omega
    nlinarith
  have hneed : 3 * n - 2 - (3 * (n / 2) - 2) ≤ (topE \ G₀.edgeFinset).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, hG0_card]
    omega
  rcases Finset.exists_subset_card_eq hneed with ⟨E, hE_sub, hE_card⟩
  let G := G₀ ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
  have hG_edges : G.edgeSet = G₀.edgeSet ∪ (E : Set (Sym2 (Fin n))) := by
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet,
      Disjoint.sdiff_eq_left (Set.disjoint_left.mpr fun e he hdiag ↦
        (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet
          (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp (hE_sub he)).1) hdiag)]
  have hG_card : G.edgeSet.ncard = 3 * n - 2 := by
    rw [hG_edges, ← SimpleGraph.coe_edgeFinset, ← Finset.coe_union, Set.ncard_coe_finset,
      Finset.card_union_of_disjoint
        (Finset.disjoint_right.mpr fun _ he ↦ (Finset.mem_sdiff.mp (hE_sub he)).2),
      hG0_card, hE_card]
    rcases hn_even with ⟨k, rfl⟩; omega
  refine ⟨G, μ, hconn₀.mono le_sup_left, hG_card, hprob, ?_, hbound⟩
  have hcompl_sub : {T : SimpleGraph (Fin n) | T ≤ G ∧ T.IsTree}ᶜ ⊆
      {T : SimpleGraph (Fin n) | T ≤ G₀ ∧ T.IsTree}ᶜ :=
    fun _ hT ⟨hle, htr⟩ ↦ hT ⟨hle.trans le_sup_left, htr⟩
  exact measure_mono_null hcompl_sub hsupp₀

/-! ### Part 3: Star graphs and `prop:online-stars` -/

/-- The star graph on vertex set `V` centered at `c : V`. -/
def starAt {V : Type*} (c : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (u = c ∨ v = c)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem starAt_adj {V : Type*} (c u v : V) :
    (starAt c).Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c) := by rw [starAt]

theorem starAt_connected {V : Type*} (c : V) : (starAt c).Connected := by
  have : Nonempty V := ⟨c⟩
  have hfrom : ∀ v : V, (starAt c).Reachable c v := fun v ↦ by
    by_cases hv : v = c
    · subst hv; exact Reachable.refl _
    · exact Adj.reachable ((starAt_adj c c v).mpr ⟨Ne.symm hv, Or.inl rfl⟩)
  exact SimpleGraph.Connected.mk fun u v ↦ (hfrom u).symm.trans (hfrom v)

theorem starAt_isAcyclic {V : Type*} (c : V) : (starAt c).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro u w hw
  have hlen := hw.three_le_length; have hnodup := hw.support_nodup
  cases w with
  | nil => simp at hlen
  | @cons _ v₁ _ h1 w1 => cases w1 with
    | nil => simp at hlen
    | @cons _ v₂ _ h2 w2 => cases w2 with
      | nil => simp at hlen
      | @cons _ v₃ _ h3 w3 =>
        rw [starAt_adj] at h1 h2 h3
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnodup
        by_cases hu : u = c
        · subst hu
          have hv2 : v₂ = u := h2.2.resolve_left (fun h ↦ h1.1 h.symm)
          exact hnodup.2.1 (hv2 ▸ SimpleGraph.Walk.end_mem_support w3)
        · have hv1 : v₁ = c := h1.2.resolve_left hu
          have hv3 : v₃ = c := h3.2.resolve_left (fun h ↦ h2.1 (hv1.trans h.symm))
          exact hnodup.1 (List.mem_cons_of_mem v₂
            (Eq.subst (motive := fun x ↦ x ∈ w3.support) (hv1.trans hv3.symm).symm
              (SimpleGraph.Walk.start_mem_support w3)))

theorem starAt_isTree {V : Type*} (c : V) : (starAt c).IsTree :=
  ⟨starAt_connected c, starAt_isAcyclic c⟩

theorem starAt_injective {V : Type*} [Fintype V] (hcard : 3 ≤ Fintype.card V) :
    Function.Injective (@starAt V) := by
  classical
  intro c₁ c₂ h; by_contra hne
  have hlt : ({c₁, c₂} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair hne, Finset.card_univ]; omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w, _, hw⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  have hadj1 : (starAt c₁).Adj c₁ w := (starAt_adj c₁ c₁ w).mpr ⟨Ne.symm hw.1, Or.inl rfl⟩
  rw [h, starAt_adj] at hadj1; exact hadj1.2.elim hne hw.2

private def starBoxPlayer {n k : ℕ} (hk : 0 < k) (center : Fin k → Fin n)
    (A : OnlineExplorer (Fin n)) : BoxPlayer (Fin n) (Fin k) where
  step t H :=
    let G : TemporalGraph (Fin n) :=
      fun s ↦ starAt (center (if hs : s < t then (H ⟨s, hs⟩).2 else ⟨0, hk⟩))
    A.pos G t

private theorem stars_hits_ge_of_oexp_le {n k : ℕ} (hk : 0 < k)
    {center : Fin k → Fin n} (hcenter : Function.Injective center)
    (A : OnlineExplorer (Fin n)) (b : ℕ → Fin k) {T : ℕ}
    (hle : A.oexp (fun t ↦ starAt (center (b t))) ≤ (T : ℕ∞)) :
    n - k - 1 ≤ (starBoxPlayer hk center A).hitsEmb center b T := by
  classical
  let G : TemporalGraph (Fin n) := fun t ↦ starAt (center (b t))
  have hvis : A.visitedBy G T = Set.univ := (A.oexp_le_natCast_iff G T).mp hle
  let K : Finset (Fin n) := Finset.univ.image center
  let L : Finset (Fin n) := Finset.univ \ K
  let L' : Finset (Fin n) := L.erase (A.pos G 0)
  have hL_card : L.card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hcenter, Finset.card_univ, Fintype.card_fin]
  have hL'_card : n - k - 1 ≤ L'.card := by
    dsimp only [L']; by_cases h0 : A.pos G 0 ∈ L
    · rw [Finset.card_erase_of_mem h0, hL_card]
    · rw [Finset.erase_eq_of_notMem h0, hL_card]; omega
  let H : Finset ℕ := (Finset.range T).filter
    (fun t ↦ (starBoxPlayer hk center A).guess b t = center (b t))
  have hguess_eq : ∀ t : ℕ, (starBoxPlayer hk center A).guess b t = A.pos G t := fun t ↦
    A.pos_congr fun s hs ↦ by simp [G, hs]
  have hex_step : ∀ v ∈ L', ∃ t ∈ H, A.pos G (t + 1) = v := fun v hv ↦ by
    have hvL : v ∈ L := Finset.mem_of_mem_erase hv
    have hv0 : v ≠ A.pos G 0 := Finset.ne_of_mem_erase hv
    have hex : ∃ s : ℕ, s ≤ T ∧ A.pos G s = v := by
      have : v ∈ A.visitedBy G T := by rw [hvis]; exact Set.mem_univ v
      exact this
    let s₀ := Nat.find hex
    have hs₀ : s₀ ≤ T ∧ A.pos G s₀ = v := Nat.find_spec hex
    let t := s₀ - 1
    have ht_succ : t + 1 = s₀ := Nat.sub_add_cancel
      (Nat.pos_of_ne_zero fun h0 ↦ hv0 (by rw [← hs₀.2, h0]))
    have hne : A.pos G (t + 1) ≠ A.pos G t := fun hEq ↦
      Nat.find_min hex (show t < s₀ by omega) ⟨by omega, by rw [← hEq, ht_succ, hs₀.2]⟩
    have hadj : (starAt (center (b t))).Adj (A.pos G t) v := by
      have := (A.pos_step_valid G t).resolve_left hne; rwa [ht_succ, hs₀.2] at this
    have hv_ne_c : v ≠ center (b t) := fun hEq ↦
      (Finset.mem_sdiff.mp hvL).2 (Finset.mem_image.mpr ⟨b t, Finset.mem_univ _, hEq.symm⟩)
    refine ⟨t, ?_, by rw [ht_succ, hs₀.2]⟩
    simp only [H, Finset.mem_filter, Finset.mem_range, hguess_eq]
    exact ⟨by omega, ((starAt_adj _ _ _).mp hadj).2.resolve_right hv_ne_c⟩
  refine hL'_card.trans (Finset.card_le_card_of_injOn
    (fun v ↦ if hv : v ∈ L' then Classical.choose (hex_step v hv) else 0)
    (fun v hv ↦ by
      have hv' : v ∈ L' := Finset.mem_coe.mp hv
      simpa only [hv', ↓reduceDIte, Finset.mem_coe] using
        (Classical.choose_spec (hex_step v hv')).1)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ by
      have hv₁' : v₁ ∈ L' := Finset.mem_coe.mp hv₁
      have hv₂' : v₂ ∈ L' := Finset.mem_coe.mp hv₂
      simp only [hv₁', hv₂', ↓reduceDIte] at heq
      rw [← (Classical.choose_spec (hex_step v₁ hv₁')).2, heq,
        (Classical.choose_spec (hex_step v₂ hv₂')).2]))

/-- **Proposition `prop:online-stars`** (`arXiv:2508.03361v1`, Section 5.4): for even `n ≥ 4`,
a set `S` of `n / 2` distinct `n`-vertex stars on `Fin n`, and any randomized online exploration
algorithm `(Ω, ν, A)` on `G ~ (S, unif)`,
`ℙ[Oexp_A(G) > n^2 / 15] ≥ 1 - exp(-n / 100)`. -/
theorem online_stars_lower_bound {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    (S : Finset (SimpleGraph (Fin n))) (hS_card : S.card = n / 2)
    (hS_stars : ∀ F ∈ S, ∃ c : Fin n, F = starAt c)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : Ω → OnlineExplorer (Fin n))
    (hinit : Measurable (fun ω ↦ (A ω).init))
    (hstep : ∀ t H v, Measurable (fun ω ↦ (A ω).step t H v)) :
    (ν.prod (rstMeasure (uniformOnFinset S))).real
      {p | ENNReal.ofReal ((n : ℝ) ^ 2 / 15) < ENat.toENNReal ((A p.1).oexp p.2)} ≥
      1 - Real.exp (-(n : ℝ) / 100) := by
  classical
  rcases hn_even with ⟨k, hk_eq⟩
  have h2k : n = 2 * k := by omega
  subst h2k
  have hk2 : 2 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hScard_k : S.card = k := by simpa [Nat.mul_div_right k (by decide : 0 < 2)] using hS_card
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have : IsProbabilityMeasure (uniformOnFinset S) :=
    isProbabilityMeasure_uniformOnFinset (Finset.card_pos.mp (by omega))
  have : IsProbabilityMeasure (uniformOnFinset (Finset.univ : Finset (Fin k))) :=
    isProbabilityMeasure_uniformOnFinset Finset.univ_nonempty
  have := isProbabilityMeasure_unifBoxMeasure hk0
  let eS : Fin k ≃ S := (S.equivFinOfCardEq hScard_k).symm
  let center : Fin k → Fin (2 * k) := fun i ↦ Classical.choose (hS_stars (eS i).1 (eS i).2)
  have hstar_eq : ∀ i : Fin k, starAt (center i) = (eS i).1 := fun i ↦
    (Classical.choose_spec (hS_stars (eS i).1 (eS i).2)).symm
  have hcenter_inj : Function.Injective center := fun a b h ↦
    eS.injective (Subtype.ext (by rw [← hstar_eq a, ← hstar_eq b, h]))
  have hS_eq : S = Finset.univ.image (starAt ∘ center) := by
    ext F; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, hstar_eq]
    exact ⟨fun hF ↦ ⟨eS.symm ⟨F, hF⟩, by simp⟩, fun ⟨i, hi⟩ ↦ hi ▸ (eS i).2⟩
  have hunif_map : (uniformOnFinset (Finset.univ : Finset (Fin k))).map (starAt ∘ center) =
      uniformOnFinset S := by
    have hinj : Function.Injective (starAt ∘ center) := fun a b h ↦
      eS.injective (Subtype.ext (by simpa [Function.comp_apply, hstar_eq] using h))
    ext B _
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
      uniformOnFinset_apply, uniformOnFinset_apply, hS_eq, Finset.card_image_of_injective _ hinj]
    congr 1
    rw [Finset.sum_image (g := starAt ∘ center) (fun _ _ _ _ h ↦ hinj h)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Measure.dirac_apply' _ MeasurableSet.of_discrete]
      by_cases hi : starAt (center i) ∈ B <;> simp [Set.indicator, hi]
  let x₀ : ℝ := ((2 * k : ℕ) : ℝ) ^ 2 / 15
  have hx0_nonneg : 0 ≤ x₀ := by positivity
  let T : ℕ := Nat.floor x₀
  have hE_eq : {p : Ω × TemporalGraph (Fin (2 * k)) |
      ENNReal.ofReal x₀ < ENat.toENNReal ((A p.1).oexp p.2)} =
      {p | (A p.1).oexp p.2 ≤ (T : ℕ∞)}ᶜ := by
    ext p; exact ofReal_lt_toENNReal_iff_not_le hx0_nonneg ((A p.1).oexp p.2)
  have hE_meas : MeasurableSet {p : Ω × TemporalGraph (Fin (2 * k)) |
      ENNReal.ofReal x₀ < ENat.toENNReal ((A p.1).oexp p.2)} :=
    hE_eq ▸ (measurableSet_onlineExplorer_oexp_le A hinit hstep T).compl
  refine measureReal_prod_ge_of_forall ν (rstMeasure (uniformOnFinset S)) hE_meas fun ω ↦ ?_
  let A₀ := A ω
  have hcompl_eq : Prod.mk ω ⁻¹' {p | ENNReal.ofReal x₀ < ENat.toENNReal ((A p.1).oexp p.2)} =
      {G : TemporalGraph (Fin (2 * k)) | A₀.oexp G ≤ (T : ℕ∞)}ᶜ := by
    ext G; exact ofReal_lt_toENNReal_iff_not_le hx0_nonneg (A₀.oexp G)
  rw [hcompl_eq, probReal_compl_eq_one_sub (measurableSet_oexp_le_det A₀ T)]
  suffices htail : (rstMeasure (uniformOnFinset S)).real {G | A₀.oexp G ≤ (T : ℕ∞)} ≤
      Real.exp (-((2 * k : ℕ) : ℝ) / 100) by linarith
  let T' : ℕ := 2 * k * (2 * k - 2) / 6
  have hT_le : T ≤ T' := by
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr ?_
    have hT_real : (T : ℝ) ≤ x₀ := Nat.floor_le hx0_nonneg
    have h6 : (T * 6 : ℝ) ≤ ((2 * k * (2 * k - 2) : ℕ) : ℝ) := by
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul]
      dsimp only [x₀] at hT_real; push_cast at hT_real ⊢; nlinarith
    exact_mod_cast h6
  let starTG : (ℕ → Fin k) → TemporalGraph (Fin (2 * k)) := fun b t ↦ starAt (center (b t))
  have hstarTG_meas : Measurable starTG := Measurable.of_eval fun t ↦
    (measurable_of_countable (starAt ∘ center)).comp (measurable_pi_apply t)
  have hmap_tg : (unifBoxMeasure k).map starTG = rstMeasure (uniformOnFinset S) := by
    simpa [hunif_map] using map_unifBoxMeasure_eq_rstMeasure hk0 (starAt ∘ center)
  have hstep1 : (rstMeasure (uniformOnFinset S)).real {G | A₀.oexp G ≤ (T : ℕ∞)} ≤
      Bin(T', invProb k).real {m : ℕ | ((k - 1 : ℕ) : ℝ) ≤ (m : ℝ)} := by
    calc (rstMeasure (uniformOnFinset S)).real {G | A₀.oexp G ≤ (T : ℕ∞)}
        ≤ (rstMeasure (uniformOnFinset S)).real {G | A₀.oexp G ≤ (T' : ℕ∞)} :=
          measureReal_mono fun G hG ↦ by
            simp only [Set.mem_ofPred_eq] at hG ⊢; exact hG.trans (Nat.cast_le.mpr hT_le)
      _ = (unifBoxMeasure k).real {b | A₀.oexp (starTG b) ≤ (T' : ℕ∞)} := by
          rw [Measure.real, Measure.real, ← hmap_tg,
            Measure.map_apply hstarTG_meas (measurableSet_oexp_le_det A₀ T')]; rfl
      _ ≤ (unifBoxMeasure k).real
            {b | ((k - 1 : ℕ) : ℝ) ≤ ((starBoxPlayer hk0 center A₀).hitsEmb center b T' : ℝ)} :=
          measureReal_mono fun b hb ↦ by
            have hhits := stars_hits_ge_of_oexp_le hk0 hcenter_inj A₀ b hb
            rw [show 2 * k - k - 1 = k - 1 by omega] at hhits; exact_mod_cast hhits
      _ ≤ Bin(T', invProb k).real {m : ℕ | ((k - 1 : ℕ) : ℝ) ≤ (m : ℝ)} :=
          (starBoxPlayer hk0 center A₀).stochDom_hitsEmb_binomial hk0 hcenter_inj T' _
  refine hstep1.trans ?_
  let μ' : ℝ := ((invProb k : unitInterval) : ℝ) * (T' : ℝ)
  let m₀ : ℝ := ((k - 1 : ℕ) : ℝ)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hT'_pos : 0 < T' := Nat.div_pos (by nlinarith [show 2 ≤ 2 * k - 2 by omega]) (by decide)
  have hμ'_pos : 0 < μ' := by dsimp only [μ']; rw [invProb_coe]; positivity
  have hm₀_eq : m₀ = (k : ℝ) - 1 := by dsimp only [m₀]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hμ'_le : μ' ≤ (2 / 3 : ℝ) * m₀ := by
    have hdiv : (T' : ℝ) ≤ ((2 * k * (2 * k - 2) : ℕ) : ℝ) / 6 := by
      exact_mod_cast Nat.cast_div_le (m := 2 * k * (2 * k - 2)) (n := 6) (α := ℝ)
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul] at hdiv
    have hT'_le : (T' : ℝ) ≤ 2 * (k : ℝ) * ((k : ℝ) - 1) / 3 := by push_cast at hdiv; linarith
    dsimp only [μ']; rw [invProb_coe, hm₀_eq]
    have h1 := mul_le_mul_of_nonneg_left hT'_le (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
    have h2 : (k : ℝ)⁻¹ * (2 * (k : ℝ) * ((k : ℝ) - 1) / 3) = (2 / 3 : ℝ) * ((k : ℝ) - 1) := by
      field_simp
    linarith
  let δ : ℝ := m₀ / μ' - 1
  have hδ_nonneg : 0 ≤ δ := by
    dsimp only [δ]; rw [sub_nonneg, one_le_div hμ'_pos]; linarith
  have hmul_eq : (1 + δ) * μ' = m₀ := by dsimp only [δ]; field_simp; ring
  have hch := binomial_real_ge_one_add_mul_le_exp T' (invProb k) hδ_nonneg
  change Bin(T', invProb k).real {m : ℕ | (1 + δ) * μ' ≤ (m : ℝ)} ≤
    Real.exp (-μ' * δ ^ 2 / (2 + 2 * δ / 3)) at hch
  rw [hmul_eq] at hch
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  have hratio : μ' * δ ^ 2 / (2 + 2 * δ / 3) = 3 * (m₀ - μ') ^ 2 / (4 * μ' + 2 * m₀) := by
    dsimp only [δ]
    rw [div_eq_div_iff (by linarith [hδ_nonneg]) (by linarith)]
    field_simp; ring
  have hlb : ((2 * k : ℕ) : ℝ) / 100 ≤ 3 * (m₀ - μ') ^ 2 / (4 * μ' + 2 * m₀) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100) (by linarith)]
    have hsq : (m₀ / 3) ^ 2 ≤ (m₀ - μ') ^ 2 := by nlinarith
    have hcross : m₀ / 14 * (4 * μ' + 2 * m₀) ≤ m₀ ^ 2 / 3 := by nlinarith
    have hm14 : ((2 * k : ℕ) : ℝ) / 100 ≤ m₀ / 14 := by push_cast; linarith
    nlinarith
  rw [show -μ' * δ ^ 2 / (2 + 2 * δ / 3) = -(μ' * δ ^ 2 / (2 + 2 * δ / 3)) by ring, hratio]
  linarith

end Papers.arxiv_2508_03361
