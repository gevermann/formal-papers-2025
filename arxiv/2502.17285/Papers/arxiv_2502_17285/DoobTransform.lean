module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Nachmias, Yuval Peres, "Every
   recurrent network has a potential tending to infinity", arXiv:2502.17285,
   https://arxiv.org/abs/2502.17285, DOI: https://doi.org/10.5802/crmath.758. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17285.Dipole
public import Papers.arxiv_2502_17285.Stopping

/-!
# Doob `h`-Transform Kernel, Initial Measure, and Green Kernel Identities

Formalizes Section 2.2 (`\label{eq:hprocessvsSRWSimple}`–`\label{claim:GhMu}`) of Asaf Nachmias and
Yuval Peres, *Every recurrent network has a potential tending to infinity* (`arXiv:2502.17285`).

## Main declarations

- `Papers.«arxiv-2502.17285».posSupport`, `Papers.«arxiv-2502.17285».mem_posSupport`,
  `Papers.«arxiv-2502.17285».root_notMem_posSupport`,
  `Papers.«arxiv-2502.17285».nonempty_posSupport`,
  `Papers.«arxiv-2502.17285».mem_posSupport_of_adj_of_ne`: positive support `S_h = {v | 0 < h v}`
  of a potential `h` and propagation of positivity along off-root paths.
- `Papers.«arxiv-2502.17285».hTransitionProb`, `Papers.«arxiv-2502.17285».hProcessKernel`,
  `Papers.«arxiv-2502.17285».instIsMarkovKernelHProcessKernel`,
  `Papers.«arxiv-2502.17285».hProcessKernel_real_singleton`,
  `Papers.«arxiv-2502.17285».prod_hProcessKernel_real_eq`: Doob `h`-transform Markov kernel on
  `posSupport h` and the telescoping path weight formula `\eqref{eq:hprocessvsSRWSimple}`.
- `Papers.«arxiv-2502.17285».hInitialMeasure`,
  `Papers.«arxiv-2502.17285».isProbabilityMeasure_hInitialMeasure`,
  `Papers.«arxiv-2502.17285».markovChainLaw_hInitialMeasure_cylinder_eq`: initial distribution
  `μ_h(v) = c(o, v) * h(v)` (`\eqref{def:mu}`) and path law relation `\eqref{eq:hprocessvsSRW}`.
- `Papers.«arxiv-2502.17285».hProcessGreenKernel`,
  `Papers.«arxiv-2502.17285».hProcessGreenKernel_eq_killedGreenKernel_mul_div`,
  `Papers.«arxiv-2502.17285».isTransient_hProcessKernel`,
  `Papers.«arxiv-2502.17285».tsum_hInitialMeasure_mul_hProcessGreenKernel`: Claim 2.3
  (`\label{claim:GhMu}`), Green kernel formulas `\eqref{eq:XvsY}`–`\eqref{eq:Gh}`, and
  transience of the `h`-process.

## Source correspondence

`PotentialKernel.tex`:
- §2.2 (lines 351–369): `posSupport`, `hTransitionProb`, `hProcessKernel`,
  `prod_hProcessKernel_real_eq`, `hInitialMeasure`, `markovChainLaw_hInitialMeasure_cylinder_eq`.
- `\label{claim:GhMu}` (lines 371–379): `hProcessGreenKernel`,
  `hProcessGreenKernel_eq_killedGreenKernel_mul_div`, `isTransient_hProcessKernel`,
  `tsum_hInitialMeasure_mul_hProcessGreenKernel`.
-/

public section

namespace Papers.arxiv_2502_17285

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Positive support `S_h = {v | 0 < h v}` of a network potential -/

section PositiveSupport

variable {V : Type*}

/-- The positive support `S_h = {v : V | 0 < h v}` of a function `h : V → ℝ`. -/
def posSupport (h : V → ℝ) : Set V := {v : V | 0 < h v}

theorem posSupport_def (h : V → ℝ) : posSupport h = {v : V | 0 < h v} := by rfl

@[simp, grind =]
theorem mem_posSupport {h : V → ℝ} {v : V} : v ∈ posSupport h ↔ 0 < h v := by rfl

/-- The root `o` never belongs to `posSupport h` for a network potential `h`. -/
theorem root_notMem_posSupport {c : V → V → ℝ≥0} {o : V} {h : V → ℝ}
    (hh : IsNetworkPotential c o h) : o ∉ posSupport h := by
  simp [mem_posSupport, hh.apply_root]

/-- Every network potential on a locally finite edge-conductance network has nonempty positive
support. -/
theorem nonempty_posSupport {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0} {o : V}
    {h : V → ℝ} (hc : IsEdgeConductance G c) (hh : IsNetworkPotential c o h) :
    (posSupport h).Nonempty := by
  have hsum := hh.sum_neighborFinset_root hc
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hzero : ∑ x ∈ G.neighborFinset o, (c o x : ℝ) * h x = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hx0 : h x = 0 := le_antisymm (not_lt.mp fun hpos ↦ by
      have : x ∈ (∅ : Set V) := hemp ▸ (mem_posSupport.mpr hpos)
      exact this) (hh.nonneg x)
    simp [hx0]
  linarith

/-- On a connected locally finite network, positivity of a potential `h` propagates across any edge
to any non-root neighbor `y ≠ o`. -/
theorem mem_posSupport_of_adj_of_ne {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}
    {o : V} {h : V → ℝ} (hconn : G.Connected) (hc : IsEdgeConductance G c)
    (hh : IsNetworkPotential c o h) {x y : V} (hx : x ∈ posSupport h) (hadj : G.Adj x y)
    (hy : y ≠ o) : y ∈ posSupport h := by
  have : Nontrivial V := ⟨⟨y, o, hy⟩⟩
  rw [mem_posSupport, hh.eq_sum_neighborFinset_of_ne hc hconn hy]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun z _ ↦ mul_nonneg (div_nonneg (NNReal.coe_nonneg _) (infVertexConductance_nonneg c y))
      (hh.nonneg z))
    ((G.mem_neighborFinset y x).mpr hadj.symm))
  exact mul_pos (div_pos (NNReal.coe_pos.mpr (hc.pos_iff.mpr hadj.symm))
    (hc.infVertexConductance_pos hconn y)) hx

/-- Positivity propagates along any finite walk avoiding the root `o`. -/
theorem walk_mem_posSupport_of_avoid_root {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} {o : V} {h : V → ℝ} (hconn : G.Connected) (hc : IsEdgeConductance G c)
    (hh : IsNetworkPotential c o h) {k : ℕ} {δ : Fin (k + 1) → V}
    (h0 : δ 0 ∈ posSupport h) (hadj : ∀ i : Fin k, G.Adj (δ i.castSucc) (δ i.succ))
    (havoid : ∀ i : Fin (k + 1), δ i ≠ o) (i : Fin (k + 1)) : δ i ∈ posSupport h := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => exact h0
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_lt_succ hm
    have hprev := ih (Nat.lt_of_succ_lt_succ (Nat.lt_succ_of_lt hm))
    exact mem_posSupport_of_adj_of_ne hconn hc hh hprev (hadj ⟨m, hm_lt⟩) (havoid ⟨m + 1, hm⟩)

end PositiveSupport

/-! ### Doob `h`-transform transition kernel and initial measure -/

section DoobKernelAndInitial

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Doob `h`-transform transition weight `p^h(x, y) = p(x, y) * h(y) / h(x)`. -/
noncomputable def hTransitionProb (c : V → V → ℝ≥0) (h : V → ℝ) (x y : V) : ℝ :=
  (infConductanceKernel c x).real {y} * h y / h x

theorem hTransitionProb_def (c : V → V → ℝ≥0) (h : V → ℝ) (x y : V) :
    hTransitionProb c h x y = (infConductanceKernel c x).real {y} * h y / h x := by rfl

/-- The Doob `h`-transform Markov kernel `p^h` on `posSupport h` (`\eqref{eq:hprocessvsSRWSimple}`).
Where `hTransitionProb c h x.1` defines a probability distribution on `posSupport h`, it assigns
mass `hTransitionProb c h x.1 y.1` to `y`; otherwise it defaults to `Measure.dirac x`. -/
noncomputable def hProcessKernel (c : V → V → ℝ≥0) (h : V → ℝ) :
    Kernel (posSupport h) (posSupport h) := by
  classical
  exact Kernel.ofFunOfCountable fun x ↦
    if Summable (fun y : posSupport h ↦ ENNReal.ofReal (hTransitionProb c h x.1 y.1)) ∧
        (∑' y : posSupport h, ENNReal.ofReal (hTransitionProb c h x.1 y.1)) = 1 then
      Measure.sum fun y : posSupport h ↦
        ENNReal.ofReal (hTransitionProb c h x.1 y.1) • Measure.dirac y
    else Measure.dirac x

theorem hProcessKernel_apply (c : V → V → ℝ≥0) (h : V → ℝ) (x : posSupport h) :
    hProcessKernel c h x =
      @ite (Measure (posSupport h))
        (Summable (fun y : posSupport h ↦ ENNReal.ofReal (hTransitionProb c h x.1 y.1)) ∧
          (∑' y : posSupport h, ENNReal.ofReal (hTransitionProb c h x.1 y.1)) = 1)
        (Classical.propDecidable _)
        (Measure.sum fun y : posSupport h ↦
          ENNReal.ofReal (hTransitionProb c h x.1 y.1) • Measure.dirac y)
        (Measure.dirac x) := by
  classical
  change (if Summable (fun y : posSupport h ↦ ENNReal.ofReal (hTransitionProb c h x.1 y.1)) ∧
        (∑' y : posSupport h, ENNReal.ofReal (hTransitionProb c h x.1 y.1)) = 1 then
      Measure.sum fun y : posSupport h ↦
        ENNReal.ofReal (hTransitionProb c h x.1 y.1) • Measure.dirac y
    else Measure.dirac x) = _
  congr 1

/-- `hProcessKernel c h` is unconditionally a Markov kernel on `posSupport h`. -/
instance instIsMarkovKernelHProcessKernel (c : V → V → ℝ≥0) (h : V → ℝ) :
    IsMarkovKernel (hProcessKernel c h) := by
  classical
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [hProcessKernel_apply]
  split_ifs with hsum
  · rw [Measure.sum_apply_of_countable]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    exact hsum.2
  · simp

/-- Initial measure `μ_h(v) = c(o, v) * h(v)` on `posSupport h` (`\eqref{def:mu}`). -/
noncomputable def hInitialMeasure (c : V → V → ℝ≥0) (o : V) (h : V → ℝ) :
    Measure (posSupport h) :=
  Measure.sum fun v : posSupport h ↦
    ENNReal.ofReal ((c o v.1 : ℝ) * h v.1) • Measure.dirac v

omit [Countable V] [MeasurableSingletonClass V] in
theorem hInitialMeasure_def (c : V → V → ℝ≥0) (o : V) (h : V → ℝ) :
    hInitialMeasure c o h = Measure.sum fun v : posSupport h ↦
      ENNReal.ofReal ((c o v.1 : ℝ) * h v.1) • Measure.dirac v := by rfl

omit [Countable V] in
@[simp, grind =]
theorem hInitialMeasure_apply_singleton (c : V → V → ℝ≥0) (o : V) (h : V → ℝ)
    (v : posSupport h) :
    hInitialMeasure c o h {v} = ENNReal.ofReal ((c o v.1 : ℝ) * h v.1) := by
  rw [hInitialMeasure_def, Measure.sum_smul_dirac_singleton]

omit [Countable V] in
@[simp, grind =]
theorem hInitialMeasure_real_singleton {c : V → V → ℝ≥0} {o : V} {h : V → ℝ}
    (hh : ∀ x, 0 ≤ h x) (v : posSupport h) :
    (hInitialMeasure c o h).real {v} = (c o v.1 : ℝ) * h v.1 := by
  rw [Measure.real, hInitialMeasure_apply_singleton,
    ENNReal.toReal_ofReal (mul_nonneg (NNReal.coe_nonneg _) (hh v.1))]

variable {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}

omit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem sum_subtype_posSupport (h : V → ℝ) [DecidablePred (· ∈ posSupport h)]
    (T : Finset V) (f : V → ℝ) (hf : ∀ z ∈ T, z ∉ posSupport h → f z = 0) :
    (∑ y ∈ T.subtype (· ∈ posSupport h), f y.1) = ∑ z ∈ T, f z := by
  classical
  have himg : (T.subtype (· ∈ posSupport h)).image Subtype.val = T.filter (· ∈ posSupport h) := by
    ext z; simp
  rw [← Finset.sum_image (f := f) (g := Subtype.val) Subtype.val_injective.injOn,
    himg, Finset.sum_filter]
  exact Finset.sum_congr rfl fun z hz ↦ by by_cases hzp : z ∈ posSupport h <;> simp [hzp, hf z hz]

private lemma hTransitionProb_tsum_one {o : V} {h : V → ℝ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hh : IsNetworkPotential c o h) (x : posSupport h) :
    Summable (fun y : posSupport h ↦ ENNReal.ofReal (hTransitionProb c h x.1 y.1)) ∧
      (∑' y : posSupport h, ENNReal.ofReal (hTransitionProb c h x.1 y.1)) = 1 := by
  classical
  have hx_ne_o : x.1 ≠ o := fun hxo ↦ root_notMem_posSupport hh (hxo ▸ x.2)
  have : Nontrivial V := ⟨⟨x.1, o, hx_ne_o⟩⟩
  have hx_pos : 0 < h x.1 := x.2
  let S : Finset (posSupport h) := (G.neighborFinset x.1).subtype (· ∈ posSupport h)
  have hzero_out : ∀ y : posSupport h, y ∉ S →
      ENNReal.ofReal (hTransitionProb c h x.1 y.1) = 0 := fun y hyS ↦ by
    have hnot_nb : y.1 ∉ G.neighborFinset x.1 := fun hnb ↦
      hyS (Finset.mem_subtype.mpr hnb)
    rw [hTransitionProb_def, infConductanceKernel_real_singleton_of_pos
      (hc.isLocallyFiniteConductance.finite_support x.1)
      (hc.infVertexConductance_pos hconn x.1),
      hc.eq_zero_iff.mpr (mt (G.mem_neighborFinset x.1 y.1).mpr hnot_nb)]
    simp
  have htsum_eq : (∑' y : posSupport h, ENNReal.ofReal (hTransitionProb c h x.1 y.1)) =
      ∑ y ∈ S, ENNReal.ofReal (hTransitionProb c h x.1 y.1) :=
    tsum_eq_sum hzero_out
  have hsum_real : (∑ y ∈ S, hTransitionProb c h x.1 y.1) = 1 := by
    have hsub_eq : (∑ y ∈ S, hTransitionProb c h x.1 y.1) =
        ∑ z ∈ G.neighborFinset x.1, hTransitionProb c h x.1 z :=
      sum_subtype_posSupport h (G.neighborFinset x.1) (fun z ↦ hTransitionProb c h x.1 z)
        fun z _ hz ↦ by
          rw [mem_posSupport] at hz
          have hz0 : h z = 0 := le_antisymm (not_lt.mp hz) (hh.nonneg z)
          simp [hTransitionProb_def, hz0]
    rw [hsub_eq]
    simp_rw [hTransitionProb_def, ← Finset.sum_div,
      infConductanceKernel_real_singleton_of_pos
        (hc.isLocallyFiniteConductance.finite_support x.1)
        (hc.infVertexConductance_pos hconn x.1)]
    rw [← hh.eq_sum_neighborFinset_of_ne hc hconn hx_ne_o, div_self hx_pos.ne']
  have hof_sum : ENNReal.ofReal (∑ y ∈ S, hTransitionProb c h x.1 y.1) =
      ∑ y ∈ S, ENNReal.ofReal (hTransitionProb c h x.1 y.1) :=
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      div_nonneg (mul_nonneg measureReal_nonneg (hh.nonneg y.1)) hx_pos.le
  refine ⟨CompleteLattice.summable, htsum_eq.trans ?_⟩
  rw [← hof_sum, hsum_real, ENNReal.ofReal_one]

/-- Single-step transition probability of `hProcessKernel c h` on `posSupport h`. -/
theorem hProcessKernel_real_singleton {o : V} {h : V → ℝ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hh : IsNetworkPotential c o h) (x y : posSupport h) :
    (hProcessKernel c h x).real {y} =
      (infConductanceKernel c x.1).real {y.1} * h y.1 / h x.1 := by
  classical
  rw [Measure.real, hProcessKernel_apply]
  split_ifs with hok
  · rw [Measure.sum_smul_dirac_singleton]
    dsimp only [hTransitionProb]
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg measureReal_nonneg (hh.nonneg y.1)) x.2.le)]
  · exact absurd (hTransitionProb_tsum_one hconn hc hh x) hok

/-- `hProcessKernel c h x {y} = 0` whenever `¬ G.Adj x.1 y.1`. -/
theorem hProcessKernel_apply_eq_zero_of_not_adj {o : V} {h : V → ℝ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hh : IsNetworkPotential c o h) {x y : posSupport h}
    (hnadj : ¬ G.Adj x.1 y.1) : hProcessKernel c h x {y} = 0 := by
  have hx_ne_o : x.1 ≠ o := fun hxo ↦ root_notMem_posSupport hh (hxo ▸ x.2)
  have : Nontrivial V := ⟨⟨x.1, o, hx_ne_o⟩⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real,
    hProcessKernel_real_singleton hconn hc hh x y,
    infConductanceKernel_real_singleton_of_pos
      (hc.isLocallyFiniteConductance.finite_support x.1)
      (hc.infVertexConductance_pos hconn x.1),
    hc.eq_zero_iff.mpr hnadj]
  simp

/-- **Telescoping path weight formula (`\eqref{eq:hprocessvsSRWSimple}`)**: for any finite path
`γ : Fin (k + 1) → posSupport h`,
`∏ i, p^h(γ_i, γ_{i+1}) = (∏ i, p(γ_i, γ_{i+1})) * (h(γ_k) / h(γ_0))`. -/
theorem prod_hProcessKernel_real_eq {o : V} {h : V → ℝ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hh : IsNetworkPotential c o h) :
    ∀ (k : ℕ) (γ : Fin (k + 1) → posSupport h),
      (∏ i : Fin k, (hProcessKernel c h (γ i.castSucc)).real {γ i.succ}) =
        (∏ i : Fin k, (infConductanceKernel c (γ i.castSucc).1).real {(γ i.succ).1}) *
          (h (γ (Fin.last k)).1 / h (γ 0).1)
  | 0, γ => by
    have h0 : 0 < h (γ 0).1 := (γ 0).2
    simp [Fin.last, div_self h0.ne']
  | k + 1, γ => by
    have hrec := prod_hProcessKernel_real_eq hconn hc hh k (Fin.init γ)
    have hinit_h : (∏ i : Fin k, (hProcessKernel c h (Fin.init γ i.castSucc)).real
          {Fin.init γ i.succ}) =
        ∏ i : Fin k, (hProcessKernel c h (γ i.castSucc.castSucc)).real
          {γ i.castSucc.succ} :=
      Finset.prod_congr rfl fun i _ ↦ by simp only [Fin.init, Fin.castSucc_succ]
    have hinit_v : (∏ i : Fin k, (infConductanceKernel c (Fin.init γ i.castSucc).1).real
          {(Fin.init γ i.succ).1}) =
        ∏ i : Fin k, (infConductanceKernel c (γ i.castSucc.castSucc).1).real
          {(γ i.castSucc.succ).1} :=
      Finset.prod_congr rfl fun i _ ↦ by simp only [Fin.init, Fin.castSucc_succ]
    rw [hinit_h, hinit_v] at hrec
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, hrec,
      hProcessKernel_real_singleton hconn hc hh, Fin.succ_last]
    have hmid : 0 < h (γ (Fin.last k).castSucc).1 := (γ (Fin.last k).castSucc).2
    calc (∏ i : Fin k, (infConductanceKernel c (γ i.castSucc.castSucc).1).real
            {(γ i.castSucc.succ).1}) *
          (h (γ (Fin.last k).castSucc).1 / h (γ 0).1) *
          ((infConductanceKernel c (γ (Fin.last k).castSucc).1).real
            {(γ (Fin.last (k + 1))).1} *
            h (γ (Fin.last (k + 1))).1 / h (γ (Fin.last k).castSucc).1)
        = (∏ i : Fin k, (infConductanceKernel c (γ i.castSucc.castSucc).1).real
            {(γ i.castSucc.succ).1}) *
          (infConductanceKernel c (γ (Fin.last k).castSucc).1).real
            {(γ (Fin.last (k + 1))).1} *
          (h (γ (Fin.last (k + 1))).1 / h (γ 0).1) := by
            field_simp [hmid.ne']

omit [MeasurableSingletonClass V] in
/-- For any potential `h` on a locally finite edge-conductance network `(G, c, o)`,
`hInitialMeasure c o h` is a probability measure on `posSupport h`. -/
theorem isProbabilityMeasure_hInitialMeasure {o : V} {h : V → ℝ} (hc : IsEdgeConductance G c)
    (hh : IsNetworkPotential c o h) : IsProbabilityMeasure (hInitialMeasure c o h) := by
  classical
  refine ⟨?_⟩
  rw [hInitialMeasure_def, Measure.sum_apply_of_countable]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  let S : Finset (posSupport h) := (G.neighborFinset o).subtype (· ∈ posSupport h)
  have htsum_eq : (∑' v : posSupport h, ENNReal.ofReal ((c o v.1 : ℝ) * h v.1)) =
      ∑ v ∈ S, ENNReal.ofReal ((c o v.1 : ℝ) * h v.1) :=
    tsum_eq_sum fun v hvS ↦ by
      have hnot : v.1 ∉ G.neighborFinset o := fun hnb ↦ hvS (Finset.mem_subtype.mpr hnb)
      rw [hc.eq_zero_iff.mpr (mt (G.mem_neighborFinset o v.1).mpr hnot)]
      simp
  have hsum_one : (∑ v ∈ S, (c o v.1 : ℝ) * h v.1) = 1 := by
    have hsub_eq : (∑ v ∈ S, (c o v.1 : ℝ) * h v.1) =
        ∑ x ∈ G.neighborFinset o, (c o x : ℝ) * h x :=
      sum_subtype_posSupport h (G.neighborFinset o) (fun z ↦ (c o z : ℝ) * h z)
        fun z _ hz ↦ by
          rw [mem_posSupport] at hz
          have hz0 : h z = 0 := le_antisymm (not_lt.mp hz) (hh.nonneg z)
          simp [hz0]
    rw [hsub_eq, hh.sum_neighborFinset_root hc]
  have hof_sum : ENNReal.ofReal (∑ v ∈ S, (c o v.1 : ℝ) * h v.1) =
      ∑ v ∈ S, ENNReal.ofReal ((c o v.1 : ℝ) * h v.1) :=
    ENNReal.ofReal_sum_of_nonneg fun v _ ↦ mul_nonneg (NNReal.coe_nonneg _) (hh.nonneg v.1)
  rw [htsum_eq, ← hof_sum, hsum_one, ENNReal.ofReal_one]

/-- **Initial-measure path identity (`\eqref{eq:hprocessvsSRW}`)**: for any finite path
`γ : Fin (k + 1) → posSupport h` starting at a neighbor of `o`,
`ℙ^h_{μ_h}(Y_0 = γ_0, ..., Y_k = γ_k) =
  c_o * ℙ_o(X_0 = o, X_1 = γ_0, ..., X_{k+1} = γ_k) * h(γ_k)`. -/
theorem markovChainLaw_hInitialMeasure_cylinder_eq {o : V} {h : V → ℝ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hh : IsNetworkPotential c o h) (k : ℕ)
    (γ : Fin (k + 1) → posSupport h) (hadj0 : G.Adj o (γ 0).1) :
    (markovChainLaw (hInitialMeasure c o h) (hProcessKernel c h)).real
        {ω : ℕ → posSupport h | ∀ i : Fin (k + 1), ω i.1 = γ i} =
      infVertexConductance c o *
        (markovChainLaw (Measure.dirac o) (infConductanceKernel c)).real
          {ω : ℕ → V | ∀ i : Fin (k + 2),
            ω i.1 = Fin.cons (α := fun _ ↦ V) o (fun j ↦ (γ j).1) i} *
        h (γ (Fin.last k)).1 := by
  have : Nontrivial V := ⟨⟨o, (γ 0).1, hadj0.ne⟩⟩
  have _ := isProbabilityMeasure_hInitialMeasure hc hh
  let δ : Fin (k + 2) → V := Fin.cons (α := fun _ ↦ V) o (fun j ↦ (γ j).1)
  have hpre_h : Measurable (fun (ω : ℕ → posSupport h) (i : Fin (k + 1)) ↦ ω i.1) := by fun_prop
  have hpre_v : Measurable (fun (ω : ℕ → V) (i : Fin (k + 2)) ↦ ω i.1) := by fun_prop
  have hset_h : {ω : ℕ → posSupport h | ∀ i : Fin (k + 1), ω i.1 = γ i} =
      (fun (ω : ℕ → posSupport h) (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' {γ} := by ext ω; simp [funext_iff]
  have hset_v : {ω : ℕ → V | ∀ i : Fin (k + 2), ω i.1 = δ i} =
      (fun (ω : ℕ → V) (i : Fin (k + 2)) ↦ ω i.1) ⁻¹' {δ} := by ext ω; simp [funext_iff]
  rw [Measure.real, hset_h, ← Measure.map_apply hpre_h (measurableSet_singleton γ),
    markovChainLaw_map_prefix_apply_singleton, ENNReal.toReal_mul, ENNReal.toReal_prod]
  change (hInitialMeasure c o h).real {γ 0} *
      (∏ i : Fin k, (hProcessKernel c h (γ i.castSucc)).real {γ i.succ}) = _
  rw [hInitialMeasure_real_singleton hh.nonneg (γ 0),
    prod_hProcessKernel_real_eq hconn hc hh k γ]
  rw [Measure.real, hset_v, ← Measure.map_apply hpre_v (measurableSet_singleton _),
    markovChainLaw_map_prefix_apply_singleton, show δ 0 = o from rfl,
    Measure.dirac_apply' _ (measurableSet_singleton o), Set.indicator_of_mem rfl, Pi.one_apply,
    one_mul, ENNReal.toReal_prod, Fin.prod_univ_succ]
  change (c o (γ 0).1 : ℝ) * h (γ 0).1 *
      ((∏ i : Fin k, (infConductanceKernel c (γ i.castSucc).1).real {(γ i.succ).1}) *
        (h (γ (Fin.last k)).1 / h (γ 0).1)) =
    infVertexConductance c o *
      ((infConductanceKernel c o).real {(γ 0).1} *
        ∏ i : Fin k, (infConductanceKernel c (γ i.castSucc).1).real {(γ i.succ).1}) *
      h (γ (Fin.last k)).1
  have h0_pos : 0 < h (γ 0).1 := (γ 0).2
  have hco := hc.infVertexConductance_mul_infConductanceKernel_real hconn o (γ 0).1
  calc (c o (γ 0).1 : ℝ) * h (γ 0).1 *
        ((∏ i : Fin k, (infConductanceKernel c (γ i.castSucc).1).real {(γ i.succ).1}) *
          (h (γ (Fin.last k)).1 / h (γ 0).1))
      = (c o (γ 0).1 : ℝ) *
          (∏ i : Fin k, (infConductanceKernel c (γ i.castSucc).1).real {(γ i.succ).1}) *
          h (γ (Fin.last k)).1 := by field_simp [h0_pos.ne']
    _ = infVertexConductance c o *
          ((infConductanceKernel c o).real {(γ 0).1} *
            ∏ i : Fin k, (infConductanceKernel c (γ i.castSucc).1).real {(γ i.succ).1}) *
          h (γ (Fin.last k)).1 := by rw [← hco]; ring

end DoobKernelAndInitial

/-! ### Green kernel and transience of the `h`-process (Claim 2.3) -/

section DoobGreenKernel

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Green kernel `𝒢^h(x, y) = ∑_{k ≥ 0} ℙ^h_x(Y_k = y)` of the `h`-process on `posSupport h`. -/
noncomputable def hProcessGreenKernel (c : V → V → ℝ≥0) (h : V → ℝ)
    (x y : posSupport h) : ℝ :=
  ∑' k : ℕ, (markovChainLaw (Measure.dirac x) (hProcessKernel c h)).real {ω | ω k = y}

theorem hProcessGreenKernel_def (c : V → V → ℝ≥0) (h : V → ℝ) (x y : posSupport h) :
    hProcessGreenKernel c h x y =
      ∑' k : ℕ, (markovChainLaw (Measure.dirac x) (hProcessKernel c h)).real {ω | ω k = y} := by
  rfl

variable {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}

/-- Step-`k` transition probability relation between the `h`-process and the killed walk. -/
theorem prob_hProcess_eq_killedEvent_mul_div {o : V} {h : V → ℝ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hh : IsNetworkPotential c o h) (x y : posSupport h) (k : ℕ) :
    (markovChainLaw (Measure.dirac x) (hProcessKernel c h)).real {ω | ω k = y} =
      (markovChainLaw (Measure.dirac x.1) (infConductanceKernel c)).real
        {ω | ω k = y.1 ∧ (k : WithTop ℕ) < hittingAfter (fun j ω ↦ ω j) {o} 0 ω} *
        (h y.1 / h x.1) := by
  classical
  have hx_ne_o : x.1 ≠ o := fun hxo ↦ root_notMem_posSupport hh (hxo ▸ x.2)
  have : Nontrivial V := ⟨⟨x.1, o, hx_ne_o⟩⟩
  let B : Finset V := (finite_setOf_dist_le hconn x.1 k).toFinset
  have hmem_B : ∀ {z : V}, G.dist x.1 z ≤ k → z ∈ B := fun hz ↦
    (finite_setOf_dist_le hconn x.1 k).mem_toFinset.mpr hz
  let S_h : Finset (posSupport h) := B.subtype (· ∈ posSupport h)
  let PathH : Type _ := {γ : Fin (k + 1) → S_h //
    (γ 0).1 = x ∧ (γ (Fin.last k)).1 = y ∧
      ∀ i : Fin k, G.Adj ((γ i.castSucc).1).1 ((γ i.succ).1).1}
  let PathV : Type _ := {δ : Fin (k + 1) → B //
    (δ 0).1 = x.1 ∧ (δ (Fin.last k)).1 = y.1 ∧
      (∀ i : Fin k, G.Adj (δ i.castSucc).1 (δ i.succ).1) ∧
      ∀ i : Fin (k + 1), (δ i).1 ≠ o}
  let e : PathH ≃ PathV :=
    { toFun := fun ⟨γ, h0, hk, hadj⟩ ↦
        ⟨fun i ↦ ⟨(γ i).1.1, (Finset.mem_subtype.mp (γ i).2)⟩,
          congrArg Subtype.val h0, congrArg Subtype.val hk, hadj,
          fun i hio ↦ root_notMem_posSupport hh (hio ▸ (γ i).1.2)⟩
      invFun := fun ⟨δ, h0, hk, hadj, havoid⟩ ↦
        ⟨fun i ↦ ⟨⟨(δ i).1, walk_mem_posSupport_of_avoid_root hconn hc hh (h0 ▸ x.2) hadj havoid i⟩,
            Finset.mem_subtype.mpr (δ i).2⟩,
          Subtype.ext h0, Subtype.ext hk, hadj⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext (Subtype.ext rfl))
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext rfl) }
  let cylH : PathH → Set (ℕ → posSupport h) := fun γ ↦
    {ω | ∀ i : Fin (k + 1), ω i.1 = (γ.1 i).1}
  let cylV : PathV → Set (ℕ → V) := fun δ ↦
    {ω | ∀ i : Fin (k + 1), ω i.1 = (δ.1 i).1}
  let Ph := markovChainLaw (Measure.dirac x) (hProcessKernel c h)
  let Pv := markovChainLaw (Measure.dirac x.1) (infConductanceKernel c)
  have hcylH_meas : ∀ γ : PathH, MeasurableSet (cylH γ) := fun γ ↦ by
    have heq : cylH γ = ⋂ i : Fin (k + 1), (fun ω : ℕ → posSupport h ↦ ω i.1) ⁻¹' {(γ.1 i).1} := by
      ext ω; simp [cylH]
    exact heq ▸ MeasurableSet.iInter fun i ↦
      (measurableSet_singleton _).preimage (measurable_pi_apply i.1)
  have hcylV_meas : ∀ δ : PathV, MeasurableSet (cylV δ) := fun δ ↦ by
    have heq : cylV δ = ⋂ i : Fin (k + 1), (fun ω : ℕ → V ↦ ω i.1) ⁻¹' {(δ.1 i).1} := by
      ext ω; simp [cylV]
    exact heq ▸ MeasurableSet.iInter fun i ↦
      (measurableSet_singleton _).preimage (measurable_pi_apply i.1)
  have haeH : ({ω : ℕ → posSupport h | ω k = y} : Set (ℕ → posSupport h)) =ᵐ[Ph]
      ⋃ γ : PathH, cylH γ := by
    have hstep_ae : ∀ i : Fin k, ∀ᵐ ω ∂Ph, G.Adj (ω i.1).1 (ω (i.1 + 1)).1 := fun i ↦ by
      have hbad : MeasurableSet {p : posSupport h × posSupport h | ¬ G.Adj p.1.1 p.2.1} :=
        {p : posSupport h × posSupport h | ¬ G.Adj p.1.1 p.2.1}.to_countable.measurableSet
      rw [ae_iff]
      change Ph ((fun ω : ℕ → posSupport h ↦ (ω i.1, ω (i.1 + 1))) ⁻¹'
        {p : posSupport h × posSupport h | ¬ G.Adj p.1.1 p.2.1}) = 0
      rw [← Measure.map_apply ((measurable_pi_apply i.1).prodMk (measurable_pi_apply (i.1 + 1)))
          hbad,
        markovChainLaw_map_pair_succ (Measure.dirac x) (hProcessKernel c h) i.1,
        Measure.compProd_apply hbad,
        lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hbad)]
      refine Eventually.of_forall fun u ↦ ?_
      simp only [Pi.zero_apply]
      change hProcessKernel c h u {v : posSupport h | ¬ G.Adj u.1 v.1} = 0
      rw [← Measure.sum_smul_dirac (hProcessKernel c h u), Measure.sum_apply_of_countable]
      refine tsum_eq_zero_iff.mpr fun v ↦ ?_
      rw [smul_apply, smul_eq_mul,
        Measure.dirac_apply' v {z : posSupport h | ¬ G.Adj u.1 z.1}.to_countable.measurableSet]
      by_cases hadj : G.Adj u.1 v.1
      · simp [hadj]
      · rw [hProcessKernel_apply_eq_zero_of_not_adj hconn hc hh hadj]; simp
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (hProcessKernel c h) x,
      ae_all_iff.mpr hstep_ae] with ω hω0 hall
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cylH]
    refine ⟨fun hωk ↦ ?_, fun ⟨γ, hγ⟩ ↦ ?_⟩
    · have hdist : ∀ j ≤ k, G.dist x.1 (ω j).1 ≤ j := fun j hjk ↦ by
        induction j with
        | zero => simp [hω0]
        | succ m ih =>
          have h1 : G.dist (ω m).1 (ω (m + 1)).1 = 1 :=
            SimpleGraph.dist_eq_one_iff_adj.mpr (hall ⟨m, by omega⟩)
          have htri : G.dist x.1 (ω (m + 1)).1 ≤
              G.dist x.1 (ω m).1 + G.dist (ω m).1 (ω (m + 1)).1 := hconn.dist_triangle
          have hle := ih (Nat.le_of_succ_le hjk)
          linarith
      let γ : PathH := ⟨fun i ↦ ⟨ω i.1, Finset.mem_subtype.mpr
          (hmem_B ((hdist i.1 (Nat.le_of_lt_succ i.2)).trans (Nat.lt_succ_iff.mp i.2)))⟩,
        Subtype.ext (congrArg Subtype.val hω0),
        Subtype.ext (by simp [Fin.val_last, hωk]), fun i ↦ hall i⟩
      exact ⟨γ, fun _ ↦ rfl⟩
    · have hk := hγ (Fin.last k)
      rw [Fin.val_last, γ.2.2.1] at hk; exact hk
  have haeV : ({ω : ℕ → V | ω k = y.1 ∧
        (k : WithTop ℕ) < hittingAfter (fun j ω ↦ ω j) {o} 0 ω} : Set (ℕ → V)) =ᵐ[Pv]
      ⋃ δ : PathV, cylV δ := by
    have hstep_ae : ∀ i : Fin k, ∀ᵐ ω ∂Pv, G.Adj (ω i.1) (ω (i.1 + 1)) := fun i ↦ by
      have hbad : MeasurableSet {p : V × V | ¬ G.Adj p.1 p.2} :=
        {p : V × V | ¬ G.Adj p.1 p.2}.to_countable.measurableSet
      rw [ae_iff]
      change Pv ((fun ω : ℕ → V ↦ (ω i.1, ω (i.1 + 1))) ⁻¹' {p : V × V | ¬ G.Adj p.1 p.2}) = 0
      rw [← Measure.map_apply ((measurable_pi_apply i.1).prodMk (measurable_pi_apply (i.1 + 1)))
          hbad,
        markovChainLaw_map_pair_succ (Measure.dirac x.1) (infConductanceKernel c) i.1,
        Measure.compProd_apply hbad,
        lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hbad)]
      refine Eventually.of_forall fun u ↦ ?_
      simp only [Pi.zero_apply]; change infConductanceKernel c u {v : V | ¬ G.Adj u v} = 0
      rw [← Measure.sum_smul_dirac (infConductanceKernel c u), Measure.sum_apply_of_countable]
      refine tsum_eq_zero_iff.mpr fun v ↦ ?_
      rw [smul_apply, smul_eq_mul,
        Measure.dirac_apply' v {z : V | ¬ G.Adj u z}.to_countable.measurableSet]
      by_cases hadj : G.Adj u v
      · simp [hadj]
      · rw [infConductanceKernel_apply_singleton_of_pos
          (hc.isLocallyFiniteConductance.finite_support u)
          (hc.infVertexConductance_pos hconn u), hc.eq_zero_iff.mpr hadj]; simp
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (infConductanceKernel c) x.1,
      ae_all_iff.mpr hstep_ae] with ω hω0 hall
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cylV]
    refine ⟨fun ⟨hωk, hav⟩ ↦ ?_, fun ⟨δ, hδ⟩ ↦ ?_⟩
    · have hdist : ∀ j ≤ k, G.dist x.1 (ω j) ≤ j := fun j hjk ↦ by
        induction j with
        | zero => simp [hω0]
        | succ m ih =>
          have h1 : G.dist (ω m) (ω (m + 1)) = 1 :=
            SimpleGraph.dist_eq_one_iff_adj.mpr (hall ⟨m, by omega⟩)
          have htri : G.dist x.1 (ω (m + 1)) ≤
              G.dist x.1 (ω m) + G.dist (ω m) (ω (m + 1)) := hconn.dist_triangle
          have hle := ih (Nat.le_of_succ_le hjk)
          linarith
      let δ : PathV := ⟨fun i ↦ ⟨ω i.1, hmem_B ((hdist i.1 (Nat.le_of_lt_succ i.2)).trans
          (Nat.lt_succ_iff.mp i.2))⟩,
        hω0, by simp [Fin.val_last, hωk], fun i ↦ hall i, fun i hio ↦
          notMem_of_lt_hittingAfter ((WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp i.2)).trans_lt hav)
            (Nat.zero_le _) hio⟩
      exact ⟨δ, fun _ ↦ rfl⟩
    · refine ⟨?_, ?_⟩
      · have hk := hδ (Fin.last k); rw [Fin.val_last, δ.2.2.1] at hk; exact hk
      · rw [← not_le, Nat.cast_withTop, hittingAfter_le_iff]
        rintro ⟨j, ⟨_, hjk⟩, hjo⟩
        have hj_eq := hδ ⟨j, Nat.lt_succ_of_le hjk⟩
        exact δ.2.2.2.2 ⟨j, Nat.lt_succ_of_le hjk⟩ (hj_eq.symm.trans hjo)
  have hdisjH : Pairwise (Function.onFun Disjoint cylH) := fun γ₁ γ₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Subtype.ext (funext fun i ↦
      Subtype.ext ((h1 i).symm.trans (h2 i))))
  have hdisjV : Pairwise (Function.onFun Disjoint cylV) := fun δ₁ δ₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Subtype.ext (funext fun i ↦
      Subtype.ext ((h1 i).symm.trans (h2 i))))
  have hterm : ∀ γ : PathH, Ph.real (cylH γ) = Pv.real (cylV (e γ)) * (h y.1 / h x.1) := fun γ ↦ by
    have hpre_h : Measurable (fun (ω : ℕ → posSupport h) (i : Fin (k + 1)) ↦ ω i.1) := by fun_prop
    have hpre_v : Measurable (fun (ω : ℕ → V) (i : Fin (k + 1)) ↦ ω i.1) := by fun_prop
    have hset_h : cylH γ = (fun (ω : ℕ → posSupport h) (i : Fin (k + 1)) ↦ ω i.1) ⁻¹'
        {fun i ↦ (γ.1 i).1} := by ext ω; simp [cylH, funext_iff]
    have hset_v : cylV (e γ) = (fun (ω : ℕ → V) (i : Fin (k + 1)) ↦ ω i.1) ⁻¹'
        {fun i ↦ ((e γ).1 i).1} := by ext ω; simp [cylV, funext_iff]
    rw [Measure.real, hset_h, ← Measure.map_apply hpre_h (measurableSet_singleton _),
      markovChainLaw_map_prefix_apply_singleton, γ.2.1,
      Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_of_mem rfl, Pi.one_apply,
      one_mul, ENNReal.toReal_prod]
    change (∏ i : Fin k, (hProcessKernel c h (γ.1 i.castSucc).1).real {(γ.1 i.succ).1}) = _
    rw [prod_hProcessKernel_real_eq hconn hc hh k (fun i ↦ (γ.1 i).1), γ.2.1, γ.2.2.1]
    rw [Measure.real, hset_v, ← Measure.map_apply hpre_v (measurableSet_singleton _),
      markovChainLaw_map_prefix_apply_singleton, (e γ).2.1,
      Measure.dirac_apply' _ (measurableSet_singleton x.1), Set.indicator_of_mem rfl, Pi.one_apply,
      one_mul, ENNReal.toReal_prod]
    rfl
  rw [measureReal_congr haeH, measureReal_congr haeV,
    measureReal_iUnion_fintype hdisjH hcylH_meas,
    measureReal_iUnion_fintype hdisjV hcylV_meas,
    Finset.sum_mul, ← e.sum_comp]
  exact Finset.sum_congr rfl fun γ _ ↦ hterm γ

/-- **Claim 2.3, equation `\eqref{eq:XvsY}`**: for any network potential `h` and
`x, y ∈ posSupport h`, `𝒢^h(x, y) = 𝒢_o(x, y) * (h(y) / h(x))`. -/
theorem hProcessGreenKernel_eq_killedGreenKernel_mul_div {o : V} {h : V → ℝ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hh : IsNetworkPotential c o h) (x y : posSupport h) :
    hProcessGreenKernel c h x y = killedGreenKernel c o x.1 y.1 * (h y.1 / h x.1) := by
  rw [hProcessGreenKernel_def, killedGreenKernel_def, ← tsum_mul_right]
  exact tsum_congr fun k ↦ prob_hProcess_eq_killedEvent_mul_div hconn hc hh x y k

/-- **Claim 2.3, transience**: for any network potential `h` on a connected locally finite
conductance network, the `h`-process `hProcessKernel c h` is transient at every state
`x : posSupport h`. -/
theorem isTransient_hProcessKernel {o : V} {h : V → ℝ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hh : IsNetworkPotential c o h) (x : posSupport h) :
    (hProcessKernel c h).IsTransient x := by
  rw [Kernel.isTransient_iff, Kernel.isRecurrent_iff_tsum_eq_top]
  have hsumm := (summable_killedGreenTerm hconn hc o x.1 x.1).mul_right (h x.1 / h x.1)
  have heq : (fun k : ℕ ↦ ((hProcessKernel c h ^ k) x {x}).toReal) =
      fun k : ℕ ↦ (markovChainLaw (Measure.dirac x.1) (infConductanceKernel c)).real
        {ω | ω k = x.1 ∧ (k : WithTop ℕ) < hittingAfter (fun j ω ↦ ω j) {o} 0 ω} *
        (h x.1 / h x.1) := funext fun k ↦ by
    have hpow := (HasLaw.id (μ := markovChainLaw (Measure.dirac x)
      (hProcessKernel c h))).eval_markovChainLaw (Measure.dirac x) (hProcessKernel c h) k
    rw [Measure.dirac_bind (hProcessKernel c h ^ k).measurable] at hpow
    have hpow' : ((hProcessKernel c h ^ k) x).real {x} =
        (markovChainLaw (Measure.dirac x) (hProcessKernel c h)).real {ω | ω k = x} := by
      simpa using (hpow.measureReal_eq (measurableSet_singleton x)).symm
    rw [← Measure.real, hpow', prob_hProcess_eq_killedEvent_mul_div hconn hc hh x x k]
  rw [← heq] at hsumm
  intro htop
  have hof := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsumm
  simp_rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at hof
  rw [htop] at hof
  exact ENNReal.ofReal_ne_top hof

private lemma killedGreenKernel_eq_zero_of_notMem_posSupport {o : V} {h : V → ℝ}
    (hconn : G.Connected) (hc : IsEdgeConductance G c) (hh : IsNetworkPotential c o h)
    {z : V} (hz : z ∉ posSupport h) {y : V} (hy : y ∈ posSupport h) :
    killedGreenKernel c o z y = 0 := by
  by_cases hzo : z = o
  · subst hzo; exact killedGreenKernel_root_left c z y
  · have : Nontrivial V := ⟨⟨z, o, hzo⟩⟩
    rw [killedGreenKernel_def]
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    rw [measureReal_eq_zero_iff]
    let Pz := markovChainLaw (Measure.dirac z) (infConductanceKernel c)
    have hstep_ae : ∀ i : Fin n, ∀ᵐ ω ∂Pz, G.Adj (ω i.1) (ω (i.1 + 1)) := fun i ↦ by
      have hbad : MeasurableSet {p : V × V | ¬ G.Adj p.1 p.2} :=
        {p : V × V | ¬ G.Adj p.1 p.2}.to_countable.measurableSet
      rw [ae_iff]
      change Pz ((fun ω : ℕ → V ↦ (ω i.1, ω (i.1 + 1))) ⁻¹' {p : V × V | ¬ G.Adj p.1 p.2}) = 0
      rw [← Measure.map_apply ((measurable_pi_apply i.1).prodMk (measurable_pi_apply (i.1 + 1)))
          hbad,
        markovChainLaw_map_pair_succ (Measure.dirac z) (infConductanceKernel c) i.1,
        Measure.compProd_apply hbad,
        lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hbad)]
      refine Eventually.of_forall fun u ↦ ?_
      simp only [Pi.zero_apply]; change infConductanceKernel c u {v : V | ¬ G.Adj u v} = 0
      rw [← Measure.sum_smul_dirac (infConductanceKernel c u), Measure.sum_apply_of_countable]
      refine tsum_eq_zero_iff.mpr fun v ↦ ?_
      rw [smul_apply, smul_eq_mul,
        Measure.dirac_apply' v {w : V | ¬ G.Adj u w}.to_countable.measurableSet]
      by_cases hadj : G.Adj u v
      · simp [hadj]
      · rw [infConductanceKernel_apply_singleton_of_pos
          (hc.isLocallyFiniteConductance.finite_support u)
          (hc.infVertexConductance_pos hconn u), hc.eq_zero_iff.mpr hadj]; simp
    have hnull : Pz {ω | ¬ (ω 0 = z ∧ ∀ i : Fin n, G.Adj (ω i.1) (ω (i.1 + 1)))} = 0 :=
      ae_iff.mp (by filter_upwards [markovChainLaw_dirac_ae_apply_zero (infConductanceKernel c) z,
        ae_all_iff.mpr hstep_ae] with ω h0 hall; exact ⟨h0, hall⟩)
    refine measure_mono_null (fun ω ⟨hyn, hav⟩ ↦ ?_) hnull
    rintro ⟨h0, hadj⟩
    let δ : Fin (n + 1) → V := fun i ↦ ω (Fin.rev i).1
    have hδ0 : δ 0 ∈ posSupport h := by
      change ω (Fin.rev (0 : Fin (n + 1))).1 ∈ posSupport h
      simp [Fin.rev_zero, hyn, hy]
    have hδadj : ∀ i : Fin n, G.Adj (δ i.castSucc) (δ i.succ) := fun i ↦ by
      dsimp only [δ]
      have hidx : (Fin.rev i.succ).1 + 1 = (Fin.rev i.castSucc).1 := by
        simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
      exact (hidx ▸ hadj ⟨(Fin.rev i.succ).1, by simp [Fin.val_rev]; omega⟩).symm
    have hδavoid : ∀ i : Fin (n + 1), δ i ≠ o := fun i hio ↦ by
      rw [← not_le, Nat.cast_withTop, hittingAfter_le_iff] at hav
      exact hav ⟨(Fin.rev i).1, ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (Fin.rev i).2⟩, hio⟩
    have hlast := walk_mem_posSupport_of_avoid_root hconn hc hh hδ0 hδadj hδavoid (Fin.last n)
    dsimp only [δ] at hlast
    rw [Fin.rev_last, Fin.val_zero, h0] at hlast
    exact hz hlast

/-- **Claim 2.3, equation `\eqref{eq:Gh}`**: on a recurrent connected locally finite network,
`𝒢^h(μ_h, y) = ∑_{x ∈ S_h} μ_h(x) * 𝒢^h(x, y) = h(y) * c_y` for every `y ∈ posSupport h`. -/
theorem tsum_hInitialMeasure_mul_hProcessGreenKernel {o : V} {h : V → ℝ} (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (hrec : (infConductanceKernel c).IsRecurrent o)
    (hh : IsNetworkPotential c o h) (y : posSupport h) :
    (∑' x : posSupport h,
      (hInitialMeasure c o h).real {x} * hProcessGreenKernel c h x y) =
      h y.1 * infVertexConductance c y.1 := by
  classical
  have hy_ne_o : y.1 ≠ o := fun hyo ↦ root_notMem_posSupport hh (hyo ▸ y.2)
  have : Nontrivial V := ⟨⟨y.1, o, hy_ne_o⟩⟩
  let S : Finset (posSupport h) := (G.neighborFinset o).subtype (· ∈ posSupport h)
  have htsum_eq : (∑' x : posSupport h,
        (hInitialMeasure c o h).real {x} * hProcessGreenKernel c h x y) =
      ∑ x ∈ S, (hInitialMeasure c o h).real {x} * hProcessGreenKernel c h x y :=
    tsum_eq_sum fun x hxS ↦ by
      have hnot : x.1 ∉ G.neighborFinset o := fun hnb ↦ hxS (Finset.mem_subtype.mpr hnb)
      rw [hInitialMeasure_real_singleton hh.nonneg x,
        hc.eq_zero_iff.mpr (mt (G.mem_neighborFinset o x.1).mpr hnot)]
      simp
  have hterm : ∀ x : posSupport h,
      (hInitialMeasure c o h).real {x} * hProcessGreenKernel c h x y =
        (c o x.1 : ℝ) * killedGreenKernel c o x.1 y.1 * h y.1 := fun x ↦ by
    have hx_pos : 0 < h x.1 := x.2
    rw [hInitialMeasure_real_singleton hh.nonneg x,
      hProcessGreenKernel_eq_killedGreenKernel_mul_div hconn hc hh x y]
    field_simp [hx_pos.ne']
  rw [htsum_eq, Finset.sum_congr rfl fun x _ ↦ hterm x]
  have hsub_eq : (∑ x ∈ S, (c o x.1 : ℝ) * killedGreenKernel c o x.1 y.1 * h y.1) =
      ∑ z ∈ G.neighborFinset o, (c o z : ℝ) * killedGreenKernel c o z y.1 * h y.1 :=
    sum_subtype_posSupport h (G.neighborFinset o)
      (fun z ↦ (c o z : ℝ) * killedGreenKernel c o z y.1 * h y.1)
      fun z _ hz ↦ by
        rw [killedGreenKernel_eq_zero_of_notMem_posSupport hconn hc hh hz y.2]; simp
  have hcy := hc.infVertexConductance_pos hconn y.1
  have hroot_sum := sum_neighborFinset_mul_greenDensity_root hconn hc hrec hy_ne_o
  have hgreen_sum : (∑ z ∈ G.neighborFinset o, (c o z : ℝ) * killedGreenKernel c o z y.1) =
      infVertexConductance c y.1 := by
    have hmul : (∑ z ∈ G.neighborFinset o, (c o z : ℝ) * killedGreenKernel c o z y.1) =
        (∑ z ∈ G.neighborFinset o, (c o z : ℝ) * greenDensity c o z y.1) *
          infVertexConductance c y.1 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ ↦ by
        rw [greenDensity_def]
        field_simp [hcy.ne']
    rw [hmul, hroot_sum, one_mul]
  rw [hsub_eq, ← Finset.sum_mul, hgreen_sum, mul_comm]

end DoobGreenKernel

end Papers.arxiv_2502_17285

end
