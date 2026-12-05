module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Evans Hedges, "$x$ Plays Pokemon, for
   Almost-Every $x$", arXiv:2512.23143 (v1), https://arxiv.org/abs/2512.23143. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_23143/README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2512_23143.SynchronizingGame

import Mathlib.Probability.Independence.InfinitePi

/-!
# Stochastic Finite-State Games with True Random Number Generators

This module formalizes the stochastic game result (with a true random number generator) of
C. Evans Hedges, *$x$ Plays Pokémon, for Almost-Every $x$* (`arXiv:2512.23143v1`):

1. **RNG word cylinders and full support**: finite-word cylinders `rngWordCylinder k R` on the
   infinite product sample space `ℕ → ρ`, exact product-measure formula under the i.i.d. RNG
   measure `Measure.infinitePi (fun _ : ℕ ↦ μ)`, and characterization of full finite-word support
   `HasFullWordSupport` via positivity of single-symbol probabilities `∀ r : ρ, 0 < μ {r}`.
2. **Disjoint-block independence and geometric decay**: for any finite RNG word `R` of positive
   probability and any sequence of pairwise disjoint block starting indices
   `t k + R.length ≤ t (k + 1)`, the probability of missing `R` on the first `n` blocks is
   `(1 - P(R))^n`, which tends to `0` as `n → ∞` (`infinitePi_avoid_disjoint_blocks_eq_zero`).
3. **Disjunctive numbers win games with true RNG with probability `1`**: combining the quadratic
   synchronizing word `(W, R)` for `M : DFA (Fin b × ρ) V`, infinitely many disjoint occurrences of
   `W` in a disjunctive number `x` (`Real.IsDisjunctiveInBase.exists_disjoint_occurrences`), and the
   geometric-decay hitting bound yields probability-`1` winning from every starting state
   (`disjunctiveInBase_wins_with_rng_ae`, `disjunctiveInBase_wins_with_rng_prob_one`,
   `disjunctive_wins_with_rng_prob_one`, `ae_wins_with_rng_prob_one`).
4. **Non-vacuity and sharpness witnesses**: a concrete 3-state, 2-button, 2-outcome (`Bool`) game
   with a fair coin RNG where winning requires both the right buttons and RNG outcomes, together
   with a degenerate Dirac RNG showing that full support cannot be dropped.

## Main declarations

* `Papers.arxiv_2512_23143.rngWordCylinder`,
  `Papers.arxiv_2512_23143.HasFullWordSupport`,
  `Papers.arxiv_2512_23143.infinitePi_rngWordCylinder`,
  `Papers.arxiv_2512_23143.hasFullWordSupport_infinitePi_iff`.
* `Papers.arxiv_2512_23143.WinsWithRng`,
  `Papers.arxiv_2512_23143.infinitePi_avoid_disjoint_blocks_eq_zero`,
  `Papers.arxiv_2512_23143.disjunctiveInBase_wins_with_rng_ae`,
  `Papers.arxiv_2512_23143.disjunctiveInBase_wins_with_rng_prob_one`,
  `Papers.arxiv_2512_23143.disjunctive_wins_with_rng_ae`,
  `Papers.arxiv_2512_23143.disjunctive_wins_with_rng_prob_one`,
  `Papers.arxiv_2512_23143.ae_wins_with_rng_prob_one`,
  `Papers.arxiv_2512_23143.ae_wins_all_rng_games_prob_one`.

## Source correspondence

* `plays_pokemon.tex` (`arXiv:2512.23143v1`):
  * Section 3, final Theorem and preceding paragraph (lines 155–161) and Section 1 (line 82) —
    `rngWordCylinder`, `HasFullWordSupport`, `WinsWithRng`,
    `infinitePi_avoid_disjoint_blocks_eq_zero`, `disjunctiveInBase_wins_with_rng_ae`,
    `disjunctiveInBase_wins_with_rng_prob_one`, `disjunctive_wins_with_rng_ae`,
    `disjunctive_wins_with_rng_prob_one`, `ae_wins_with_rng_prob_one`,
    `ae_wins_all_rng_games_prob_one`.
-/

@[expose] public section

namespace Papers.arxiv_2512_23143

open MeasureTheory PaperLib

/-! ### RNG word cylinders and full support -/

section RngCylinders

variable {ρ : Type*}

/-- The cylinder event that an infinite RNG sequence `ω : ℕ → ρ` produces the finite word `R`
starting at step `k`. -/
def rngWordCylinder (k : ℕ) (R : List ρ) : Set (ℕ → ρ) :=
  {ω | List.infSlice ω k R.length = R}

/-- Definitional expansion of `rngWordCylinder`. -/
theorem rngWordCylinder_def (k : ℕ) (R : List ρ) :
    rngWordCylinder k R = {ω | List.infSlice ω k R.length = R} :=
  rfl

/-- Membership characterization for `rngWordCylinder`. -/
@[simp, grind =]
theorem mem_rngWordCylinder_iff {k : ℕ} {R : List ρ} {ω : ℕ → ρ} :
    ω ∈ rngWordCylinder k R ↔ List.infSlice ω k R.length = R :=
  Iff.rfl

/-- The cylinder event of the empty RNG word is the whole sample space. -/
@[simp]
theorem rngWordCylinder_nil (k : ℕ) :
    rngWordCylinder k ([] : List ρ) = Set.univ := by
  ext ω
  simp [rngWordCylinder_def]

/-- Characterization of `rngWordCylinder k R` as a finite intersection of single-coordinate
preimages. -/
theorem rngWordCylinder_eq_iInter (k : ℕ) (R : List ρ) :
    rngWordCylinder k R = ⋂ j : Fin R.length, (fun ω : ℕ → ρ ↦ ω (k + j.1)) ⁻¹' {R[j.1]} := by
  ext ω
  simp only [mem_rngWordCylinder_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h j
    have hget := congrArg (fun l : List ρ ↦ l[j.1]?) h
    rw [List.getElem?_infSlice] at hget
    simp only [j.isLt, ↓reduceIte, List.getElem?_eq_getElem, Option.some.injEq] at hget
    exact hget
  · intro h
    refine List.ext_getElem (List.length_infSlice _ _ _) fun j hj1 hj2 ↦ ?_
    rw [List.getElem_infSlice]
    exact h ⟨j, hj2⟩

/-- Every finite RNG word cylinder is measurable whenever singletons in `ρ` are measurable. -/
theorem measurableSet_rngWordCylinder [MeasurableSpace ρ] [MeasurableSingletonClass ρ]
    (k : ℕ) (R : List ρ) :
    MeasurableSet (rngWordCylinder k R) := by
  rw [rngWordCylinder_eq_iInter]
  exact MeasurableSet.iInter fun j ↦ (measurableSet_singleton _).preimage (measurable_pi_apply _)

/-- A probability measure `P` on infinite RNG sequences `ℕ → ρ` has *full support over all finite
words* if every finite word cylinder has strictly positive probability at every starting index. -/
def HasFullWordSupport [MeasurableSpace ρ] (P : Measure (ℕ → ρ)) : Prop :=
  ∀ (k : ℕ) (R : List ρ), 0 < P (rngWordCylinder k R)

/-- Definitional expansion of `HasFullWordSupport`. -/
theorem hasFullWordSupport_def [MeasurableSpace ρ] (P : Measure (ℕ → ρ)) :
    HasFullWordSupport P = ∀ (k : ℕ) (R : List ρ), 0 < P (rngWordCylinder k R) :=
  rfl

/-- Characterization of `HasFullWordSupport`. -/
@[grind =]
theorem hasFullWordSupport_iff [MeasurableSpace ρ] {P : Measure (ℕ → ρ)} :
    HasFullWordSupport P ↔ ∀ (k : ℕ) (R : List ρ), 0 < P (rngWordCylinder k R) :=
  Iff.rfl

/-- Under an i.i.d. RNG measure `Measure.infinitePi (fun _ : ℕ ↦ μ)`, the probability of a finite
word cylinder `rngWordCylinder k R` is the product of the single-step probabilities along `R`. -/
theorem infinitePi_rngWordCylinder [MeasurableSpace ρ] [MeasurableSingletonClass ρ]
    (μ : Measure ρ) [IsProbabilityMeasure μ] (k : ℕ) (R : List ρ) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) (rngWordCylinder k R) = ∏ j : Fin R.length, μ {R[j.1]} := by
  let f : Fin R.length → ℕ := fun j ↦ k + j.1
  have hf : Function.Injective f := by
    intro j₁ j₂ h
    dsimp only [f] at h
    exact Fin.ext (by omega)
  let r₀ : Fin R.length → ρ := fun j ↦ R[j.1]
  have hpre : rngWordCylinder k R = (fun ω (j : Fin R.length) ↦ ω (f j)) ⁻¹' {r₀} := by
    rw [rngWordCylinder_eq_iInter]
    ext ω
    simp [Set.mem_iInter, funext_iff, f, r₀]
  have hr₀_meas : MeasurableSet ({r₀} : Set (Fin R.length → ρ)) := by
    rw [← Set.univ_pi_singleton]
    exact MeasurableSet.univ_pi fun j ↦ measurableSet_singleton (r₀ j)
  have hmap_meas : Measurable (fun (ω : ℕ → ρ) (j : Fin R.length) ↦ ω (f j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (f j)
  rw [hpre, ← Measure.map_apply hmap_meas hr₀_meas,
    Measure.map_infinitePi_infinitePi_of_inj hf, Measure.infinitePi_singleton_of_fintype]

/-- An i.i.d. RNG measure `Measure.infinitePi (fun _ : ℕ ↦ μ)` has full support over all finite
words if and only if every single RNG symbol has strictly positive probability under `μ`. -/
theorem hasFullWordSupport_infinitePi_iff [MeasurableSpace ρ] [MeasurableSingletonClass ρ]
    (μ : Measure ρ) [IsProbabilityMeasure μ] :
    HasFullWordSupport (Measure.infinitePi (fun _ : ℕ ↦ μ)) ↔ ∀ r : ρ, 0 < μ {r} := by
  rw [hasFullWordSupport_iff]
  constructor
  · intro h r
    have hr := h 0 [r]
    rw [infinitePi_rngWordCylinder] at hr
    simpa using hr
  · intro h k R
    rw [infinitePi_rngWordCylinder, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun j _ ↦ ne_of_gt (h R[j.1])

end RngCylinders

/-! ### Disjoint-block hitting theorem and probability-1 winning -/

section StochasticWinning

/-- A real number `x` *wins* a stochastic `b`-button game `M : DFA (Fin b × ρ) V` with winning
state `vWin` from starting state `v₀` on RNG trajectory `ω : ℕ → ρ` if the paired stream
`(Real.digits (Int.fract x) b i, ω i)` reaches and stays at `vWin`. -/
def WinsWithRng {b : ℕ} [NeZero b] {V ρ : Type*} (M : DFA (Fin b × ρ) V) (vWin v₀ : V)
    (x : ℝ) (ω : ℕ → ρ) : Prop :=
  WinsStream M vWin v₀ (fun i ↦ (Real.digits (Int.fract x) b i, ω i))

/-- Definitional expansion of `WinsWithRng`. -/
theorem winsWithRng_def {b : ℕ} [NeZero b] {V ρ : Type*} (M : DFA (Fin b × ρ) V) (vWin v₀ : V)
    (x : ℝ) (ω : ℕ → ρ) :
    WinsWithRng M vWin v₀ x ω =
      WinsStream M vWin v₀ (fun i ↦ (Real.digits (Int.fract x) b i, ω i)) :=
  rfl

/-- Characterization of `WinsWithRng`. -/
@[grind =]
theorem winsWithRng_iff {b : ℕ} [NeZero b] {V ρ : Type*} {M : DFA (Fin b × ρ) V} {vWin v₀ : V}
    {x : ℝ} {ω : ℕ → ρ} :
    WinsWithRng M vWin v₀ x ω ↔
      WinsStream M vWin v₀ (fun i ↦ (Real.digits (Int.fract x) b i, ω i)) :=
  Iff.rfl

/-- When `vWin` is a sink state, `WinsWithRng M vWin v₀ x ω` holds if and only if some finite
prefix of paired button presses and RNG outputs reaches `vWin`. -/
theorem winsWithRng_iff_exists_of_isSink {b : ℕ} [NeZero b] {V ρ : Type*}
    {M : DFA (Fin b × ρ) V} {vWin : V} (hsink : IsSink M vWin) (v₀ : V) (x : ℝ) (ω : ℕ → ρ) :
    WinsWithRng M vWin v₀ x ω ↔
      ∃ N : ℕ, M.evalFrom v₀
        (List.infPrefix (fun i ↦ (Real.digits (Int.fract x) b i, ω i)) N) = vWin :=
  winsStream_iff_exists_of_isSink hsink v₀ (fun i ↦ (Real.digits (Int.fract x) b i, ω i))

private lemma infSlice_prod {α β : Type*} (s : ℕ → α) (ω : ℕ → β) (k L : ℕ) :
    List.infSlice (fun i ↦ (s i, ω i)) k L =
      List.zip (List.infSlice s k L) (List.infSlice ω k L) := by
  refine List.ext_getElem (by simp [List.length_infSlice]) fun j hj1 hj2 ↦ ?_
  simp only [List.getElem_infSlice, List.getElem_zip]

/-- If `(W, R)` zips to a synchronizing word to a sink state `vWin`, and `W` and `R` occur
simultaneously at index `k` in `x` and `ω`, then `x` wins `M` on trajectory `ω` from every
starting state `v₀`. -/
theorem winsWithRng_of_synchronizing_match {b : ℕ} [NeZero b] {V ρ : Type*}
    {M : DFA (Fin b × ρ) V} {vWin : V} (hsink : IsSink M vWin)
    {W : List (Fin b)} {R : List ρ} (hlen : W.length = R.length)
    (hsync : IsSynchronizingTo M vWin (List.zip W R))
    {x : ℝ} {ω : ℕ → ρ} {k : ℕ}
    (hW : List.infSlice (Real.digits (Int.fract x) b) k W.length = W)
    (hR : List.infSlice ω k R.length = R) (v₀ : V) :
    WinsWithRng M vWin v₀ x ω := by
  have hfac : List.IsFactorOfInf (List.zip W R) (fun i ↦ (Real.digits (Int.fract x) b i, ω i)) := by
    refine List.isFactorOfInf_iff.mpr ⟨k, ?_⟩
    have hzip_len : (List.zip W R).length = W.length := by
      simp [List.length_zip, hlen]
    rw [hzip_len, infSlice_prod, hW, hlen, hR]
  exact winsStream_of_isSynchronizingTo_of_isFactorOfInf hsink hsync hfac v₀

private lemma disjoint_block_index_injective {L : ℕ} {t : ℕ → ℕ}
    (ht : ∀ k : ℕ, t k + L ≤ t (k + 1)) :
    Function.Injective (fun p : ℕ × Fin L ↦ t p.1 + p.2.1) := by
  have hmono : ∀ a b : ℕ, a < b → t a + L ≤ t b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
      · exact (ih hlt).trans ((Nat.le_add_right (t b) L).trans (ht b))
      · exact ht a
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
  change t k₁ + j₁.1 = t k₂ + j₂.1 at heq
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hstep := hmono k₁ k₂ hlt
    omega
  · exact Prod.ext rfl (show j₁ = j₂ from Fin.ext (by omega))
  · have hstep := hmono k₂ k₁ hgt
    omega

/-- Under an i.i.d. RNG measure `Measure.infinitePi (fun _ : ℕ ↦ μ)`, if a finite RNG word `R`
has strictly positive probability under `Measure.infinitePi (fun _ : ℕ ↦ μ)`, then along any
infinite sequence of pairwise disjoint block positions `t k + R.length ≤ t (k + 1)`, the event of
never observing `R` has probability `0`. -/
theorem infinitePi_avoid_disjoint_blocks_eq_zero {ρ : Type*} [MeasurableSpace ρ]
    [MeasurableSingletonClass ρ] (μ : Measure ρ) [IsProbabilityMeasure μ]
    {R : List ρ} (hRpos : 0 < Measure.infinitePi (fun _ : ℕ ↦ μ) (rngWordCylinder 0 R))
    {t : ℕ → ℕ} (ht : ∀ k : ℕ, t k + R.length ≤ t (k + 1)) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) {ω | ∀ k : ℕ, List.infSlice ω (t k) R.length ≠ R} = 0 := by
  let P : Measure (ℕ → ρ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let S : Set (ℕ → ρ) := {ω | ∀ k : ℕ, List.infSlice ω (t k) R.length ≠ R}
  change P S = 0
  cases hlen : R.length with
  | zero =>
    have hnil : R = [] := List.eq_nil_of_length_eq_zero hlen
    have hempty : S = ∅ := by
      ext ω
      simp [S, hnil]
    rw [hempty, measure_empty]
  | succ L' =>
    let L : ℕ := R.length
    have hfinj : Function.Injective (fun p : ℕ × Fin L ↦ t p.1 + p.2.1) :=
      disjoint_block_index_injective ht
    let raw : (ℕ → ρ) → (ℕ × Fin L → ρ) := fun ω p ↦ ω (t p.1 + p.2.1)
    let g : (ℕ → ρ) → (ℕ → Fin L → ρ) := (MeasurableEquiv.curry ℕ (Fin L) ρ) ∘ raw
    have hraw_meas : Measurable raw :=
      measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (t p.1 + p.2.1)
    have hg_meas : Measurable g := (MeasurableEquiv.curry ℕ (Fin L) ρ).measurable.comp hraw_meas
    let ν : Measure (Fin L → ρ) := Measure.infinitePi (fun _ : Fin L ↦ μ)
    have hmap : P.map g = Measure.infinitePi (fun _ : ℕ ↦ ν) := by
      rw [show g = (MeasurableEquiv.curry ℕ (Fin L) ρ) ∘ raw from rfl,
        ← Measure.map_map (MeasurableEquiv.curry ℕ (Fin L) ρ).measurable hraw_meas]
      rw [Measure.map_infinitePi_infinitePi_of_inj hfinj]
      exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin L) ↦ μ)
    let r₀ : Fin L → ρ := fun j ↦ R[j.1]
    let B : Set (Fin L → ρ) := ({r₀} : Set (Fin L → ρ))ᶜ
    have hr₀_meas : MeasurableSet ({r₀} : Set (Fin L → ρ)) := by
      rw [← Set.univ_pi_singleton]
      exact MeasurableSet.univ_pi fun j ↦ measurableSet_singleton (r₀ j)
    have hB_meas : MeasurableSet B := hr₀_meas.compl
    have hν_pos : 0 < ν {r₀} := by
      rw [Measure.infinitePi_singleton_of_fintype]
      rwa [infinitePi_rngWordCylinder] at hRpos
    have hνB_eq : ν B = 1 - ν {r₀} := prob_compl_eq_one_sub hr₀_meas
    have hνB_lt : ν B < 1 := by
      rw [hνB_eq]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ne_of_gt hν_pos)
    have hle : ∀ n : ℕ, P S ≤ (ν B) ^ n := fun n ↦ by
      let A : Set (ℕ → Fin L → ρ) := (Finset.range n : Set ℕ).pi (fun _ ↦ B)
      have hA_meas : MeasurableSet A :=
        MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hB_meas
      have hsub : S ⊆ g ⁻¹' A := by
        intro ω hω k hk
        simp only [B, Set.mem_compl_iff, Set.mem_singleton_iff]
        intro heq
        apply hω k
        refine List.ext_getElem (List.length_infSlice _ _ _) fun j hj1 hj2 ↦ ?_
        rw [List.getElem_infSlice]
        exact congrFun heq ⟨j, hj2⟩
      calc
        P S ≤ P (g ⁻¹' A) := measure_mono hsub
        _ = (P.map g) A := (Measure.map_apply hg_meas hA_meas).symm
        _ = Measure.infinitePi (fun _ : ℕ ↦ ν) A := by rw [hmap]
        _ = ∏ _ ∈ Finset.range n, ν B := Measure.infinitePi_pi _ fun _ _ ↦ hB_meas
        _ = (ν B) ^ n := by simp
    have htend : Filter.Tendsto (fun n : ℕ ↦ (ν B) ^ n) Filter.atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hνB_lt
    exact le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle)

private lemma measure_eq_one_of_compl_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {s : Set Ω} (h : P sᶜ = 0) :
    P s = 1 := by
  refine le_antisymm (prob_le_one) ?_
  calc
    (1 : ENNReal) = P Set.univ := measure_univ.symm
    _ = P (s ∪ sᶜ) := by rw [Set.union_compl_self]
    _ ≤ P s + P sᶜ := measure_union_le s sᶜ
    _ = P s := by rw [h, add_zero]

/-- If `x` is base-`b` disjunctive and `M : DFA (Fin b × ρ) V` is a finite win-reducible game with
an i.i.d. full-support true RNG, then almost every RNG trajectory causes `x` to win `M` from every
starting state `v₀`. -/
theorem disjunctiveInBase_wins_with_rng_ae {b : ℕ} [NeZero b] {V : Type*} [Finite V]
    {ρ : Type*} [MeasurableSpace ρ] [MeasurableSingletonClass ρ]
    (M : DFA (Fin b × ρ) V) {vWin : V} (hwin : IsWinReducible M vWin)
    (μ : Measure ρ) [IsProbabilityMeasure μ]
    (hsupp : HasFullWordSupport (Measure.infinitePi (fun _ : ℕ ↦ μ)))
    {x : ℝ} (hx : Real.IsDisjunctiveInBase b x) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ), ∀ v₀ : V, WinsWithRng M vWin v₀ x ω := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨u, hu_sync, _⟩ := exists_synchronizing_word_le_sq M hwin
  let W : List (Fin b) := (List.unzip u).1
  let R : List ρ := (List.unzip u).2
  have hlen : W.length = R.length := by
    simp [W, R]
  have hzip : List.zip W R = u := List.zip_unzip u
  have hsync : IsSynchronizingTo M vWin (List.zip W R) := hzip.symm ▸ hu_sync
  obtain ⟨t, ht_disj, ht_occ⟩ := hx.exists_disjoint_occurrences W
  have ht_R : ∀ k : ℕ, t k + R.length ≤ t (k + 1) := by
    simpa [hlen] using ht_disj
  have hnull :
      Measure.infinitePi (fun _ : ℕ ↦ μ) {ω | ∀ k : ℕ, List.infSlice ω (t k) R.length ≠ R} = 0 :=
    infinitePi_avoid_disjoint_blocks_eq_zero μ (hsupp 0 R) ht_R
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hnull
  intro k hk
  exact hω fun v₀ ↦ winsWithRng_of_synchronizing_match hwin.isSink hlen hsync (ht_occ k) hk v₀

/-- Under the hypotheses of `disjunctiveInBase_wins_with_rng_ae`, `x` wins the stochastic game `M`
from starting state `v₀` with probability `1` with respect to the RNG. -/
theorem disjunctiveInBase_wins_with_rng_prob_one {b : ℕ} [NeZero b] {V : Type*} [Finite V]
    {ρ : Type*} [MeasurableSpace ρ] [MeasurableSingletonClass ρ]
    (M : DFA (Fin b × ρ) V) {vWin : V} (hwin : IsWinReducible M vWin)
    (μ : Measure ρ) [IsProbabilityMeasure μ]
    (hsupp : HasFullWordSupport (Measure.infinitePi (fun _ : ℕ ↦ μ)))
    {x : ℝ} (hx : Real.IsDisjunctiveInBase b x) (v₀ : V) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) {ω | WinsWithRng M vWin v₀ x ω} = 1 := by
  have hae := (disjunctiveInBase_wins_with_rng_ae M hwin μ hsupp hx).mono fun _ h ↦ h v₀
  exact measure_eq_one_of_compl_eq_zero _ (MeasureTheory.ae_iff.mp hae)

/-- Every absolutely disjunctive real number wins every finite win-reducible game with a
full-support i.i.d. true RNG almost surely (simultaneously from all starting states). -/
theorem disjunctive_wins_with_rng_ae {b : ℕ} [NeZero b] (hb : 2 ≤ b) {V : Type*} [Finite V]
    {ρ : Type*} [MeasurableSpace ρ] [MeasurableSingletonClass ρ]
    (M : DFA (Fin b × ρ) V) {vWin : V} (hwin : IsWinReducible M vWin)
    (μ : Measure ρ) [IsProbabilityMeasure μ]
    (hsupp : HasFullWordSupport (Measure.infinitePi (fun _ : ℕ ↦ μ)))
    {x : ℝ} (hx : Real.IsDisjunctive x) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ), ∀ v₀ : V, WinsWithRng M vWin v₀ x ω :=
  disjunctiveInBase_wins_with_rng_ae M hwin μ hsupp (hx.isDisjunctiveInBase hb)

/-- Every absolutely disjunctive real number wins every finite win-reducible game with a
full-support i.i.d. true RNG with probability `1` from every starting state. -/
theorem disjunctive_wins_with_rng_prob_one {b : ℕ} [NeZero b] (hb : 2 ≤ b) {V : Type*} [Finite V]
    {ρ : Type*} [MeasurableSpace ρ] [MeasurableSingletonClass ρ]
    (M : DFA (Fin b × ρ) V) {vWin : V} (hwin : IsWinReducible M vWin)
    (μ : Measure ρ) [IsProbabilityMeasure μ]
    (hsupp : HasFullWordSupport (Measure.infinitePi (fun _ : ℕ ↦ μ)))
    {x : ℝ} (hx : Real.IsDisjunctive x) (v₀ : V) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) {ω | WinsWithRng M vWin v₀ x ω} = 1 :=
  disjunctiveInBase_wins_with_rng_prob_one M hwin μ hsupp (hx.isDisjunctiveInBase hb) v₀

/-- For any fixed finite win-reducible game with a full-support i.i.d. true RNG (`b ≥ 2`),
Lebesgue almost every real number `x` wins the game with probability `1` with respect to the RNG
from every starting state `v₀`. -/
theorem ae_wins_with_rng_prob_one {b : ℕ} [NeZero b] (hb : 2 ≤ b) {V : Type*} [Finite V]
    {ρ : Type*} [MeasurableSpace ρ] [MeasurableSingletonClass ρ]
    (M : DFA (Fin b × ρ) V) {vWin : V} (hwin : IsWinReducible M vWin)
    (μ : Measure ρ) [IsProbabilityMeasure μ]
    (hsupp : HasFullWordSupport (Measure.infinitePi (fun _ : ℕ ↦ μ))) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume,
      ∀ v₀ : V, Measure.infinitePi (fun _ : ℕ ↦ μ) {ω | WinsWithRng M vWin v₀ x ω} = 1 :=
  (Real.ae_isDisjunctiveInBase hb).mono fun _ hx v₀ ↦
    disjunctiveInBase_wins_with_rng_prob_one M hwin μ hsupp hx v₀

universe u v in
/-- Lebesgue almost every real number simultaneously wins every finite win-reducible game with
a full-support i.i.d. true RNG (over any alphabet of size `b ≥ 2`) with probability `1`. -/
theorem ae_wins_all_rng_games_prob_one :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume,
      ∀ (b : ℕ) [NeZero b], 2 ≤ b →
        ∀ (W : Type u) [Finite W] (ρ : Type v) [MeasurableSpace ρ] [MeasurableSingletonClass ρ]
          (M : DFA (Fin b × ρ) W) (vWin : W),
          IsWinReducible M vWin →
            ∀ (μ : Measure ρ) [IsProbabilityMeasure μ],
              HasFullWordSupport (Measure.infinitePi (fun _ : ℕ ↦ μ)) →
                ∀ v₀ : W, Measure.infinitePi (fun _ : ℕ ↦ μ) {ω | WinsWithRng M vWin v₀ x ω} = 1 :=
  Real.ae_isDisjunctive.mono fun _ hx _ _ hb _ _ _ _ _ M _ hwin μ _ hsupp v₀ ↦
    disjunctive_wins_with_rng_prob_one hb M hwin μ hsupp hx v₀

end StochasticWinning

/-! ### Intended-domain non-vacuity and sharpness witnesses -/

section StochasticWitnesses

/-- A concrete 3-state, 2-button, 2-outcome (`Bool`) stochastic game where advancing from `0` to
`1` requires `(1, true)` and winning from `1` to `2` requires `(0, true)`, while `false` RNG
outputs reset non-winning states to `0`. -/
def exampleRngGame : DFA (Fin 2 × Bool) (Fin 3) where
  step v ar :=
    match v.1, ar.1.1, ar.2 with
    | 0, 1, true => 1
    | 1, 0, true => 2
    | 1, 1, true => 1
    | 2, _, _ => 2
    | _, _, _ => 0
  start := 0
  accept := {2}

/-- `exampleRngGame` is win-reducible to its unique winning sink state `2`. -/
theorem exampleRngGame_isWinReducible : IsWinReducible exampleRngGame 2 := by
  refine ⟨fun ar ↦ ?_, fun v ↦ ?_⟩
  · rcases ar with ⟨a, r⟩
    fin_cases a <;> cases r <;> rfl
  · fin_cases v
    · exact ⟨[(1, true), (0, true)], rfl⟩
    · exact ⟨[(0, true)], rfl⟩
    · exact ⟨[], rfl⟩

/-- The fair-coin probability measure on `Bool`, giving mass `1 / 2` to each of `true` and
`false`. -/
noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

/-- `fairCoinMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  refine ⟨?_⟩
  simp only [fairCoinMeasure, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- The i.i.d. fair-coin RNG has full support over all finite Boolean words. -/
theorem fairCoinMeasure_hasFullWordSupport :
    HasFullWordSupport (Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure)) := by
  rw [hasFullWordSupport_infinitePi_iff]
  intro r
  cases r <;> simp [fairCoinMeasure]

/-- Joint intended-domain non-vacuity witness for the stochastic game theorem: there exists an
absolutely disjunctive real number that wins `exampleRngGame` with probability `1` from every
starting state under the i.i.d. fair-coin RNG. -/
theorem exists_disjunctive_wins_exampleRngGame :
    ∃ x : ℝ, Real.IsDisjunctive x ∧
      ∀ v₀ : Fin 3,
        Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure)
          {ω | WinsWithRng exampleRngGame 2 v₀ x ω} = 1 := by
  obtain ⟨x, hx⟩ := Real.exists_isDisjunctive
  exact ⟨x, hx, fun v₀ ↦
    disjunctive_wins_with_rng_prob_one le_rfl exampleRngGame exampleRngGame_isWinReducible
      fairCoinMeasure fairCoinMeasure_hasFullWordSupport hx v₀⟩

/-- Sharpness witness for full support: if the RNG always emits `false`, no real number ever wins
`exampleRngGame` starting from state `0`, so the winning probability under the degenerate Dirac
RNG `Measure.infinitePi (fun _ ↦ Measure.dirac false)` is `0`. -/
theorem exampleRngGame_dirac_false_prob_zero (x : ℝ) :
    Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac false)
      {ω | WinsWithRng exampleRngGame 2 0 x ω} = 0 := by
  rw [Measure.infinitePi_dirac]
  have hnot : ¬ WinsWithRng exampleRngGame 2 0 x (fun _ ↦ false) := by
    rintro ⟨N, hN⟩
    have hstay : ∀ m : ℕ,
        exampleRngGame.evalFrom 0
          (List.infPrefix (fun i ↦ (Real.digits (Int.fract x) 2 i, false)) m) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.infPrefix_succ, DFA.evalFrom_append_singleton, ih]
        rcases (Real.digits (Int.fract x) 2 m) with ⟨d, hd⟩
        interval_cases d <;> rfl
    have hwinN := hN N le_rfl
    rw [hstay N] at hwinN
    revert hwinN
    decide
  have hsub :
      {ω | WinsWithRng exampleRngGame 2 0 x ω} ⊆
        ({(fun _ : ℕ ↦ false)} : Set (ℕ → Bool))ᶜ := by
    intro ω hω heq
    rw [Set.mem_singleton_iff] at heq
    exact hnot (heq ▸ hω)
  have hmeas : MeasurableSet ({(fun _ : ℕ ↦ false)} : Set (ℕ → Bool)) := by
    rw [← Set.univ_pi_singleton]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton false
  refine measure_mono_null hsub ?_
  rw [Measure.dirac_apply' _ hmeas.compl]
  simp

end StochasticWitnesses

end Papers.arxiv_2512_23143
