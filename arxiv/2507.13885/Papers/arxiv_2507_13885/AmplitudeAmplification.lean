module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin, "Quantum
   Pattern Matching with Wildcards", arXiv:2507.13885, https://arxiv.org/abs/2507.13885.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13885.QuantumPrimitives
public import Papers.arxiv_2507_13885.ThresholdCounting
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Quantum Amplitude Amplification and Coherent Subroutine Search

This module formalizes Brassard–Høyer–Mosca–Tapp amplitude amplification and coherent search over
bounded-error quantum subroutines directly in `ValueAlg` (`Cslib.Quantum.runValue`), unconditionally
under standard Lean axioms:

- **Unitary sequence composition & inversion** (`seqUnitary`, `invUnitary`, `runValue_invUnitary`):
  because the XOR value oracle `xorStep enc` is self-inverse, every `T`-query `ValueAlg` has an
  exact `T`-query inverse `ValueAlg` run using the same oracle.
- **Exact 2D Amplitude Amplification** (`ampIterateAlg`, `finalState_ampIterateAlg`): iterating
  `Q_H = A_H (2|init⟩⟨init| - I) A_H⁻¹ (I - 2 Π_G)` `j` times rotates in the 2D subspace spanned by
  the good and bad projections of `|Ψ⟩ = A_H |init⟩`, multiplying good amplitudes by
  `sin((2j + 1) θ) / √P`.
- **Unconditional sub-event cancellation bound** (`prob_ampIterateAlg_sub_le`): for every subset
  `E` of good outcomes, `Pr_j[E] ≤ (2j + 1)² · Pr_0[E]` regardless of total good probability `P`.
- **Randomized Amplitude Amplification** (`randAmpAmp`, `randAmpAmp_spec`): sampling `j < J`
  uniformly via `uniformFin J` + `ValueAlg.bind` boosts any `P ≥ 1 / (2 M)` to `≥ 32 / 100`
  while keeping every sub-event `E ⊆ G` bounded by `(2 J)² · Pr_0[E]`.
- **High-probability coherent search over bounded-error quantum subroutines** (`repeatFind`,
  `searchSubroutine`, `searchSubroutine_spec`): searches `M` bounded-error `ValueAlg` subroutines
  in `O(√M · log(1 / δ) · T_in)` coherent queries, handling promise/gap inner algorithms (Step 1
  and Case 1 of `arXiv:2507.13885`) and exact decision algorithms (Case 1 outer intervals, Case 2
  position search, and Section 3.3 block search).
-/

public section

namespace Papers.arxiv_2507_13885

open Finset Real Cslib.Quantum Cslib

section UnitarySeqAndInv

variable {ι D : Type} [Fintype ι] {b : ℕ} {enc : D ↪ BitString b}
variable {W : Type} [Fintype W]

/-- Compose a `T₁`-query unitary sequence `U₁` followed by a `T₂`-query unitary sequence `U₂`
into a single `(T₁ + T₂)`-query unitary sequence on the same state space. -/
noncomputable def seqUnitary (T₁ : ℕ)
    (U₁ U₂ : ℕ → ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W) :
    ℕ → ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W := fun t =>
  if t < T₁ then U₁ t
  else if t = T₁ then (U₂ 0).comp (U₁ T₁)
  else U₂ (t - T₁)

theorem runValue_seqUnitary (T₁ T₂ : ℕ)
    (U₁ U₂ : ℕ → ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W)
    (φ : ValueState ι (BitString b) W) (H : ι → D) :
    runValue (xorStep enc) (seqUnitary T₁ U₁ U₂) φ H (T₁ + T₂) =
      runValue (xorStep enc) U₂ (runValue (xorStep enc) U₁ φ H T₁) H T₂ := by
  have hmid : runValue (xorStep enc) (seqUnitary T₁ U₁ U₂) φ H T₁ =
      U₂ 0 (runValue (xorStep enc) U₁ φ H T₁) := by
    cases T₁ with
    | zero => simp [runValue, seqUnitary]
    | succ T₁' =>
      rw [runValue, runValue]
      have hpre : runValue (xorStep enc) (seqUnitary (T₁' + 1) U₁ U₂) φ H T₁' =
          runValue (xorStep enc) U₁ φ H T₁' :=
        runValue_congr (fun s hs => by simp [seqUnitary, show s < T₁' + 1 by omega]) φ H
      rw [hpre]
      simp [seqUnitary]
  induction T₂ with
  | zero => simpa [runValue] using hmid
  | succ r ih =>
    rw [← Nat.add_assoc, runValue, runValue, ih]
    simp only [seqUnitary, show ¬ T₁ + r + 1 < T₁ by omega, show T₁ + r + 1 ≠ T₁ by omega,
      ↓reduceIte, show T₁ + r + 1 - T₁ = r + 1 by omega]

/-- Pre-compose a unitary sequence `U` with a `0`-query unitary `V` applied before `U 0`. -/
noncomputable def preCompose (V : ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W)
    (U : ℕ → ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W) :
    ℕ → ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W := fun t =>
  if t = 0 then (U 0).comp V else U t

theorem runValue_preCompose
    (V : ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W)
    (U : ℕ → ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W)
    (φ : ValueState ι (BitString b) W) (H : ι → D) (T : ℕ) :
    runValue (xorStep enc) (preCompose V U) φ H T = runValue (xorStep enc) U (V φ) H T := by
  induction T with
  | zero => simp [runValue, preCompose]
  | succ T ih =>
    rw [runValue, runValue, ih]
    simp [preCompose]

/-- Exact `T`-query inverse unitary sequence of a `T`-query sequence `U`, using finite-dimensional
unitarity (`toLinearIsometryEquiv`) and the self-inverse property of `valueOracle (xorStep enc)`. -/
noncomputable def invUnitary (T : ℕ)
    (U : ℕ → ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W) :
    ℕ → ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W := fun t =>
  (toLinearIsometryEquiv (U (T - t))).symm.toLinearIsometry

/-- Running `U` for `T` queries then `invUnitary T U` for `T` queries is the identity. -/
theorem runValue_invUnitary_left (T : ℕ)
    (U : ℕ → ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W)
    (φ : ValueState ι (BitString b) W) (H : ι → D) :
    runValue (xorStep enc) (invUnitary T U) (runValue (xorStep enc) U φ H T) H T = φ := by
  -- Prove the general prefix statement for any `k`.
  have hgen : ∀ k : ℕ,
      runValue (xorStep enc) (fun t => (toLinearIsometryEquiv (U (k - t))).symm.toLinearIsometry)
        (runValue (xorStep enc) U φ H k) H k = φ := by
    intro k
    induction k with
    | zero =>
      simp only [runValue, Nat.sub_zero, LinearIsometryEquiv.coe_toLinearIsometry]
      rw [← toLinearIsometryEquiv_apply (U 0) φ]
      exact (toLinearIsometryEquiv (U 0)).symm_apply_apply φ
    | succ k ih =>
      -- `invUnitary (k + 1)` does `(U (k+1))⁻¹`, then `O_H`, then `invUnitary k`!
      have hfirst :
          runValue (xorStep enc)
            (fun t => (toLinearIsometryEquiv (U (k + 1 - t))).symm.toLinearIsometry)
            (runValue (xorStep enc) U φ H (k + 1)) H (1 + k) =
          runValue (xorStep enc)
            (fun t => (toLinearIsometryEquiv (U (k - t))).symm.toLinearIsometry)
            (runValue (xorStep enc) U φ H k) H k := by
        let step1 : ℕ → ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W := fun t =>
          if t = 0 then (toLinearIsometryEquiv (U (k + 1))).symm.toLinearIsometry
          else LinearIsometry.id
        let rest : ℕ → ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W := fun t =>
          (toLinearIsometryEquiv (U (k - t))).symm.toLinearIsometry
        have heq : ∀ s ≤ 1 + k,
            (fun t => (toLinearIsometryEquiv (U (k + 1 - t))).symm.toLinearIsometry) s =
            seqUnitary 1 step1 rest s := by
          intro s _
          cases s with
          | zero => simp [seqUnitary, step1]
          | succ s' =>
            cases s' with
            | zero =>
              simp only [seqUnitary, step1, rest, lt_self_iff_false, ↓reduceIte, Nat.sub_zero]
              ext x
              simp
            | succ s'' =>
              simp only [seqUnitary, rest, show ¬ s'' + 2 < 1 by omega, show s'' + 2 ≠ 1 by omega,
                ↓reduceIte, show s'' + 2 - 1 = s'' + 1 by omega,
                show k + 1 - (s'' + 2) = k - (s'' + 1) by omega]
        rw [runValue_congr heq, runValue_seqUnitary]
        have h1 : runValue (xorStep enc) step1 (runValue (xorStep enc) U φ H (k + 1)) H 1 =
            runValue (xorStep enc) U φ H k := by
          rw [show (1 : ℕ) = 0 + 1 from rfl, runValue, runValue]
          simp only [step1, Nat.succ_ne_zero, ↓reduceIte, LinearIsometry.id_apply,
            LinearIsometryEquiv.coe_toLinearIsometry]
          rw [runValue, ← toLinearIsometryEquiv_apply (U (k + 1)),
            (toLinearIsometryEquiv (U (k + 1))).symm_apply_apply, valueOracle_xorStep_self]
        rw [h1]
      exact (congrArg
        (runValue (xorStep enc)
          (fun t => (toLinearIsometryEquiv (U (k + 1 - t))).symm.toLinearIsometry)
          (runValue (xorStep enc) U φ H (k + 1)) H)
        (Nat.add_comm k 1)).trans (hfirst.trans ih)
  exact hgen T

/-- Running `invUnitary T U` for `T` queries then `U` for `T` queries is also the identity. -/
theorem runValue_invUnitary_right (T : ℕ)
    (U : ℕ → ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W)
    (ψ : ValueState ι (BitString b) W) (H : ι → D) :
    runValue (xorStep enc) U (runValue (xorStep enc) (invUnitary T U) ψ H T) H T = ψ := by
  -- Use finite-dimensional surjectivity of the linear isometry `φ ↦ runValue U φ H T`.
  let F : ValueState ι (BitString b) W →ₗᵢ[ℂ] ValueState ι (BitString b) W :=
    { toFun := fun φ => runValue (xorStep enc) U φ H T
      map_add' := fun φ₁ φ₂ => by
        induction T with
        | zero => exact map_add (U 0) φ₁ φ₂
        | succ t ih => simp only [runValue, ih, map_add]
      map_smul' := fun c φ => runValue_smul U c φ H T
      norm_map' := fun φ => norm_runValue (xorStep enc) U φ H T }
  obtain ⟨φ, hφ⟩ := (toLinearIsometryEquiv F).surjective ψ
  have hφ' : runValue (xorStep enc) U φ H T = ψ := by
    simpa [F, toLinearIsometryEquiv_apply] using hφ
  rw [← hφ', runValue_invUnitary_left]

end UnitarySeqAndInv

/-! ### Exact 2D Amplitude Amplification -/

section AmpAmpCore

variable {ι D : Type} [Fintype ι] [DecidableEq ι] {b : ℕ} {enc : D ↪ BitString b}

/-- Elementary trigonometric inequality `|sin (n * θ)| ≤ n * |sin θ|` for `n : ℕ` and `θ : ℝ`. -/
theorem abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) : |Real.sin (n * θ)| ≤ n * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc |Real.sin (n * θ) * Real.cos θ + Real.cos (n * θ) * Real.sin θ|
        ≤ |Real.sin (n * θ) * Real.cos θ| + |Real.cos (n * θ) * Real.sin θ| := abs_add_le _ _
      _ = |Real.sin (n * θ)| * |Real.cos θ| + |Real.cos (n * θ)| * |Real.sin θ| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (n * θ)| * 1 + 1 * |Real.sin θ| := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact Real.abs_cos_le_one _
      _ ≤ (n : ℝ) * |Real.sin θ| + |Real.sin θ| := by linarith
      _ = ((n : ℝ) + 1) * |Real.sin θ| := by ring

/-- Projection of a `ValueState` onto a finite set of basis states `G`. -/
noncomputable def projFinset {W : Type} (G : Finset (ι × BitString b × W))
    (ψ : ValueState ι (BitString b) W) : ValueState ι (BitString b) W := by
  classical
  exact WithLp.toLp 2 fun p => if p ∈ G then ψ.ofLp p else 0

private theorem norm_sq_projFinset {W : Type} [Fintype W] (G : Finset (ι × BitString b × W))
    (ψ : ValueState ι (BitString b) W) :
    ‖projFinset G ψ‖ ^ 2 = measureProb ψ G := by
  classical
  rw [EuclideanSpace.norm_sq_eq, measureProb, ← univ_inter G, ← sum_ite_mem]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ G <;> simp [projFinset, hp]

private theorem projFinset_add_compl {W : Type} [Fintype W] [DecidableEq W]
    (G : Finset (ι × BitString b × W)) (ψ : ValueState ι (BitString b) W) :
    projFinset G ψ + projFinset Gᶜ ψ = ψ := by
  classical
  ext p
  simp only [PiLp.add_apply, projFinset, mem_compl]
  by_cases hp : p ∈ G <;> simp [hp]

private theorem inner_projFinset_compl {W : Type} [Fintype W] [DecidableEq W]
    (G : Finset (ι × BitString b × W)) (ψ : ValueState ι (BitString b) W) :
    inner ℂ (projFinset G ψ) (projFinset Gᶜ ψ) = 0 := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine sum_eq_zero fun p _ => ?_
  simp only [Pi.star_apply, RCLike.star_def, projFinset, mem_compl]
  by_cases hp : p ∈ G <;> simp [hp]

private theorem diagPhase_projFinset {W : Type} [Fintype W] [DecidableEq W]
    (G : Finset (ι × BitString b × W)) (ψ : ValueState ι (BitString b) W) :
    diagPhase (fun p => p ∈ G) (projFinset G ψ) = -(projFinset G ψ) := by
  classical
  ext p
  simp only [diagPhase_apply, projFinset, PiLp.neg_apply]
  by_cases hp : p ∈ G <;> simp [hp]

private theorem diagPhase_projFinset_compl {W : Type} [Fintype W] [DecidableEq W]
    (G : Finset (ι × BitString b × W)) (ψ : ValueState ι (BitString b) W) :
    diagPhase (fun p => p ∈ G) (projFinset Gᶜ ψ) = projFinset Gᶜ ψ := by
  classical
  ext p
  simp only [diagPhase_apply, projFinset, mem_compl]
  by_cases hp : p ∈ G <;> simp [hp]

/-- One Amplitude Amplification iterate `Q_U` (`2 * A.queries` queries) for `A` and good predicate
`good`: implements `A_H ∘ (2|init⟩⟨init| - I) ∘ A_H⁻¹ ∘ (I - 2 Π_G)`. -/
noncomputable def ampStepUnitary {α : Type} (A : ValueAlg ι D b enc α)
    (good : α → Prop) [DecidablePred good] :
    ℕ → ValueState ι (BitString b) A.Work →ₗᵢ[ℂ] ValueState ι (BitString b) A.Work :=
  let S_G := diagPhase (κ := ι × BitString b × A.Work) (fun p => good (A.readout p))
  let S_0 := (ℂ ∙ A.init).reflection
  seqUnitary A.queries
    (preCompose S_G.toLinearIsometry (invUnitary A.queries A.unitaries))
    (preCompose S_0.toLinearIsometry A.unitaries)

/-- Unitary sequence for `j` iterations of Amplitude Amplification (`(2 * j + 1) * A.queries`
queries) starting from `A.init`. -/
noncomputable def ampIterateUnitary {α : Type} (A : ValueAlg ι D b enc α)
    (good : α → Prop) [DecidablePred good] :
    ℕ → ℕ → ValueState ι (BitString b) A.Work →ₗᵢ[ℂ] ValueState ι (BitString b) A.Work
  | 0 => A.unitaries
  | j + 1 => seqUnitary ((2 * j + 1) * A.queries) (ampIterateUnitary A good j)
      (ampStepUnitary A good)

/-- `ValueAlg` executing `j` iterations of Amplitude Amplification (`(2 * j + 1) * A.queries`
queries). -/
noncomputable def ampIterateAlg {α : Type} (j : ℕ) (A : ValueAlg ι D b enc α)
    (good : α → Prop) [DecidablePred good] : ValueAlg ι D b enc α where
  Work := A.Work
  queries := (2 * j + 1) * A.queries
  init := A.init
  norm_init := A.norm_init
  unitaries := ampIterateUnitary A good j
  readout := A.readout

/-- One application of `ampStepUnitary` equals the reflection `(2 |Ψ⟩⟨Ψ| - I) (S_G φ)`. -/
private theorem runValue_ampStepUnitary {α : Type} (A : ValueAlg ι D b enc α)
    (good : α → Prop) [DecidablePred good] (φ : ValueState ι (BitString b) A.Work) (H : ι → D) :
    runValue (xorStep enc) (ampStepUnitary A good) φ H (2 * A.queries) =
      (ℂ ∙ A.finalState H).reflection (diagPhase (fun p => good (A.readout p)) φ) := by
  set S_G := diagPhase (κ := ι × BitString b × A.Work) (fun p => good (A.readout p))
  set S_0 := (ℂ ∙ A.init).reflection
  have h2T : 2 * A.queries = A.queries + A.queries := by omega
  rw [h2T, ampStepUnitary, runValue_seqUnitary, runValue_preCompose, runValue_preCompose]
  -- Define linear isometry equivalence `F_H : φ ↦ runValue A.unitaries φ H A.queries`.
  let F : ValueState ι (BitString b) A.Work →ₗᵢ[ℂ] ValueState ι (BitString b) A.Work :=
    { toFun := fun x => runValue (xorStep enc) A.unitaries x H A.queries
      map_add' := fun x y => by
        induction A.queries with
        | zero => exact map_add (A.unitaries 0) x y
        | succ t ih => simp only [runValue, ih, map_add]
      map_smul' := fun c x => runValue_smul A.unitaries c x H A.queries
      norm_map' := fun x => norm_runValue (xorStep enc) A.unitaries x H A.queries }
  set x := runValue (xorStep enc) (invUnitary A.queries A.unitaries) (S_G φ) H A.queries
  have hFx : F x = S_G φ := runValue_invUnitary_right A.queries A.unitaries (S_G φ) H
  have hFinit : F A.init = A.finalState H := rfl
  rw [← hFx, ← hFinit]
  change F (S_0 x) = (ℂ ∙ F A.init).reflection (F x)
  rw [Submodule.reflection_apply, Submodule.reflection_apply,
    Submodule.starProjection_singleton, Submodule.starProjection_singleton,
    F.norm_map, A.norm_init, one_pow, RCLike.ofReal_one, div_one, div_one, F.inner_map_map,
    map_sub, map_nsmul, map_smul]

/-- **Exact 2D Amplitude Amplification Theorem**: after `j` iterations starting from `A.init`,
letting `Ψ = A.finalState H`, `G = {p | good (A.readout p)}`, `P = A.prob H good`, and
`θ = arcsin (√P)`:
- if `P = 0`, the state is `Ψ`;
- if `P = 1`, the state is `(-1)^j • Ψ`;
- if `0 < P < 1`, the state is
  `(sin((2j + 1) θ) / √P) • Π_G Ψ + (cos((2j + 1) θ) / √(1 - P)) • Π_{Gᶜ} Ψ`. -/
theorem finalState_ampIterateAlg {α : Type} (j : ℕ) (A : ValueAlg ι D b enc α)
    (good : α → Prop) [DecidablePred good] (H : ι → D) :
    let Ψ := A.finalState H
    let G : Finset (ι × BitString b × A.Work) := univ.filter fun p => good (A.readout p)
    let P := A.prob H good
    let θ := Real.arcsin (Real.sqrt P)
    let S_j := runValue (xorStep enc) (ampIterateUnitary A good j) A.init H
      ((2 * j + 1) * A.queries)
    (P = 0 → S_j = Ψ) ∧
    (P = 1 → S_j = ((-1 : ℂ) ^ j) • Ψ) ∧
    (0 < P → P < 1 → S_j =
      (((Real.sin ((2 * j + 1) * θ) / Real.sqrt P : ℝ) : ℂ)) • projFinset G Ψ +
      (((Real.cos ((2 * j + 1) * θ) / Real.sqrt (1 - P) : ℝ) : ℂ)) • projFinset Gᶜ Ψ) := by
  intro Ψ G P θ S_j
  have hΨ_norm : ‖Ψ‖ = 1 := A.norm_finalState H
  have hP0 : 0 ≤ P := A.prob_nonneg H good
  have hP1 : P ≤ 1 := A.prob_le_one H good
  have hPG : ‖projFinset G Ψ‖ ^ 2 = P := norm_sq_projFinset G Ψ
  have hPGc : ‖projFinset Gᶜ Ψ‖ ^ 2 = 1 - P := by
    rw [norm_sq_projFinset, measureProb]
    have hsum := sum_filter_add_sum_filter_not
      (s := (univ : Finset (ι × BitString b × A.Work)))
      (p := fun p => good (A.readout p)) (f := fun p => ‖Ψ.ofLp p‖ ^ 2)
    have htot : ∑ p : ι × BitString b × A.Work, ‖Ψ.ofLp p‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hΨ_norm, one_pow]
    have hG_eq : ∑ p ∈ G, ‖Ψ.ofLp p‖ ^ 2 = P := rfl
    have hGc_eq : Gᶜ = univ.filter fun p => ¬ good (A.readout p) := by ext p; simp [G]
    rw [hGc_eq]
    linarith
  have hSG_eq : diagPhase (fun p => good (A.readout p)) = diagPhase (fun p => p ∈ G) := by
    ext ψ p; simp [G]
  have hstep_eq (k : ℕ) :
      runValue (xorStep enc) (ampIterateUnitary A good (k + 1)) A.init H
          ((2 * (k + 1) + 1) * A.queries) =
        (ℂ ∙ Ψ).reflection (diagPhase (fun p => p ∈ G)
          (runValue (xorStep enc) (ampIterateUnitary A good k) A.init H
            ((2 * k + 1) * A.queries))) := by
    rw [ampIterateUnitary]
    have hq : (2 * (k + 1) + 1) * A.queries = (2 * k + 1) * A.queries + 2 * A.queries := by ring
    rw [hq, runValue_seqUnitary, runValue_ampStepUnitary, hSG_eq]
  refine ⟨?_, ?_, ?_⟩
  · -- Case `P = 0`: `projFinset G Ψ = 0`, so `S_G Ψ = Ψ` and `(2|Ψ⟩⟨Ψ| - I) Ψ = Ψ`.
    intro hPzero
    have hGzero : projFinset G Ψ = 0 := by
      rw [hPzero] at hPG
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hPG)
    have hΨGc : Ψ = projFinset Gᶜ Ψ := by
      have h := projFinset_add_compl G Ψ
      rw [hGzero, zero_add] at h
      exact h.symm
    dsimp only [S_j]
    induction j with
    | zero =>
      simp only [Nat.mul_zero, zero_add, one_mul, ampIterateUnitary]
      rfl
    | succ k ih =>
      rw [hstep_eq k, ih, hΨGc, diagPhase_projFinset_compl, ← hΨGc]
      rw [Submodule.reflection_apply, Submodule.starProjection_singleton,
        inner_self_eq_norm_sq_to_K, hΨ_norm]
      simp [two_smul]
  · -- Case `P = 1`: `projFinset Gᶜ Ψ = 0`, so `S_G Ψ = -Ψ` and `(2|Ψ⟩⟨Ψ| - I)(-Ψ) = -Ψ`.
    intro hPone
    have hGczero : projFinset Gᶜ Ψ = 0 := by
      rw [hPone, sub_self] at hPGc
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hPGc)
    have hΨG : Ψ = projFinset G Ψ := by
      have h := projFinset_add_compl G Ψ
      rw [hGczero, add_zero] at h
      exact h.symm
    dsimp only [S_j]
    induction j with
    | zero =>
      simp only [Nat.mul_zero, zero_add, one_mul, pow_zero, one_smul, ampIterateUnitary]
      rfl
    | succ k ih =>
      rw [hstep_eq k, ih, map_smul, map_smul, hΨG, diagPhase_projFinset, ← hΨG, map_neg]
      have hrefl_self : (ℂ ∙ Ψ).reflection Ψ = Ψ := by
        rw [Submodule.reflection_apply, Submodule.starProjection_singleton,
          inner_self_eq_norm_sq_to_K, hΨ_norm]
        simp [two_smul]
      rw [hrefl_self, smul_neg, pow_succ, mul_neg_one, neg_smul]
  · -- Case `0 < P < 1`: exact 2D rotation by `2 θ`.
    intro hPpos hPlt1
    set sP := Real.sqrt P
    set sQ := Real.sqrt (1 - P)
    have hsP_pos : 0 < sP := Real.sqrt_pos.mpr hPpos
    have hsQ_pos : 0 < sQ := Real.sqrt_pos.mpr (by linarith)
    have hsP_sq : sP ^ 2 = P := Real.sq_sqrt hPpos.le
    have hsQ_sq : sQ ^ 2 = 1 - P := Real.sq_sqrt (by linarith)
    have hsinθ : Real.sin θ = sP :=
      Real.sin_arcsin (by linarith) (Real.sqrt_le_one.mpr hPlt1.le)
    have hcosθ : Real.cos θ = sQ := by
      rw [show θ = Real.arcsin sP from rfl, Real.cos_arcsin, hsP_sq]
    set g := projFinset G Ψ
    set b_vec := projFinset Gᶜ Ψ
    have hgb_sum : g + b_vec = Ψ := projFinset_add_compl G Ψ
    have hgg : inner ℂ g g = (P : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hPG]
    have hbb : inner ℂ b_vec b_vec = ((1 - P : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hPGc]
    have hgb : inner ℂ g b_vec = 0 := inner_projFinset_compl G Ψ
    have hbg : inner ℂ b_vec g = 0 := by rw [← inner_conj_symm, hgb, map_zero]
    have hΨg : inner ℂ Ψ g = (P : ℂ) := by
      rw [← hgb_sum, inner_add_left, hgg, hbg, add_zero]
    have hΨb : inner ℂ Ψ b_vec = ((1 - P : ℝ) : ℂ) := by
      rw [← hgb_sum, inner_add_left, hgb, hbb, zero_add]
    dsimp only [S_j]
    induction j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, hsinθ, hcosθ,
        div_self hsP_pos.ne', div_self hsQ_pos.ne', Complex.ofReal_one, one_smul, hgb_sum,
        ampIterateUnitary]
      rfl
    | succ k ih =>
      rw [hstep_eq k, ih, map_add, map_smul, map_smul, diagPhase_projFinset,
        diagPhase_projFinset_compl]
      set S := Real.sin ((2 * k + 1) * θ)
      set C := Real.cos ((2 * k + 1) * θ)
      set v := (((S / sP : ℝ) : ℂ)) • (-g) + (((C / sQ : ℝ) : ℂ)) • b_vec
      have hinner_v : inner ℂ Ψ v = ((Real.cos ((2 * k + 2) * θ) : ℝ) : ℂ) := by
        dsimp only [v]
        rw [inner_add_right, inner_smul_right, inner_smul_right, inner_neg_right, hΨg, hΨb]
        have h1 : (S / sP) * P = S * sP := by
          rw [← hsP_sq, sq]; field_simp [hsP_pos.ne']
        have h2 : (C / sQ) * (1 - P) = C * sQ := by
          rw [← hsQ_sq, sq]; field_simp [hsQ_pos.ne']
        have htrig : Real.cos ((2 * (k : ℝ) + 2) * θ) = C * sQ - S * sP := by
          rw [show (2 * (k : ℝ) + 2) * θ = (2 * k + 1) * θ + θ by ring,
            Real.cos_add, hsinθ, hcosθ]
        rw [htrig]
        have h1' : ((S / sP : ℝ) : ℂ) * (P : ℂ) = ((S * sP : ℝ) : ℂ) := by
          exact_mod_cast h1
        have h2' : ((C / sQ : ℝ) : ℂ) * ((1 - P : ℝ) : ℂ) = ((C * sQ : ℝ) : ℂ) := by
          exact_mod_cast h2
        push_cast at h1' h2' ⊢
        linear_combination -h1' + h2'
      rw [Submodule.reflection_apply, Submodule.starProjection_singleton, hΨ_norm, one_pow,
        RCLike.ofReal_one, div_one, hinner_v]
      have harg : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * k + 1) * θ + 2 * θ := by push_cast; ring
      have hcoeff_g :
          2 * Real.cos ((2 * (k : ℝ) + 2) * θ) + S / sP =
            Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) / sP := by
        have hrel : 2 * Real.cos ((2 * (k : ℝ) + 2) * θ) * sP + S =
            Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) := by
          rw [← hsinθ, show (2 * (k : ℝ) + 2) * θ = (2 * k + 1) * θ + θ by ring, harg,
            Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
          dsimp only [S]
          linear_combination -2 * Real.sin ((2 * (k : ℝ) + 1) * θ) * Real.sin_sq_add_cos_sq θ
        rw [← hrel, add_div, mul_div_cancel_right₀ _ hsP_pos.ne']
      have hcoeff_b :
          2 * Real.cos ((2 * (k : ℝ) + 2) * θ) - C / sQ =
            Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) / sQ := by
        have hrel : 2 * Real.cos ((2 * (k : ℝ) + 2) * θ) * sQ - C =
            Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) := by
          rw [← hcosθ, show (2 * (k : ℝ) + 2) * θ = (2 * k + 1) * θ + θ by ring, harg,
            Real.cos_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
          dsimp only [C]
          ring
        rw [← hrel, sub_div, mul_div_cancel_right₀ _ hsQ_pos.ne']
      rw [← hgb_sum, two_nsmul]
      dsimp only [v]
      have hcg : (2 : ℂ) * ((Real.cos ((2 * (k : ℝ) + 2) * θ) : ℝ) : ℂ) + ((S / sP : ℝ) : ℂ) =
          ((Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) / sP : ℝ) : ℂ) := by
        exact_mod_cast hcoeff_g
      have hcb : (2 : ℂ) * ((Real.cos ((2 * (k : ℝ) + 2) * θ) : ℝ) : ℂ) - ((C / sQ : ℝ) : ℂ) =
          ((Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) / sQ : ℝ) : ℂ) := by
        exact_mod_cast hcoeff_b
      rw [← hcg, ← hcb, smul_add, add_smul, sub_smul, smul_neg]
      rw [show ((2 : ℂ) * ((Real.cos ((2 * (k : ℝ) + 2) * θ) : ℝ) : ℂ)) • g =
          ((Real.cos ((2 * (k : ℝ) + 2) * θ) : ℝ) : ℂ) • g +
          ((Real.cos ((2 * (k : ℝ) + 2) * θ) : ℝ) : ℂ) • g by rw [← add_smul, two_mul]]
      rw [show ((2 : ℂ) * ((Real.cos ((2 * (k : ℝ) + 2) * θ) : ℝ) : ℂ)) • b_vec =
          ((Real.cos ((2 * (k : ℝ) + 2) * θ) : ℝ) : ℂ) • b_vec +
          ((Real.cos ((2 * (k : ℝ) + 2) * θ) : ℝ) : ℂ) • b_vec by rw [← add_smul, two_mul]]
      abel

/-- Exact good probability after `j` iterations of Amplitude Amplification:
`sin²((2j + 1) arcsin √P)`. -/
theorem prob_ampIterateAlg_good {α : Type} (j : ℕ) (A : ValueAlg ι D b enc α)
    (good : α → Prop) [DecidablePred good] (H : ι → D) :
    (ampIterateAlg j A good).prob H good =
      Real.sin ((2 * j + 1) * Real.arcsin (Real.sqrt (A.prob H good))) ^ 2 := by
  classical
  obtain ⟨h0, h1, hmid⟩ := finalState_ampIterateAlg j A good H
  set P := A.prob H good
  have hP0 : 0 ≤ P := A.prob_nonneg H good
  have hP1 : P ≤ 1 := A.prob_le_one H good
  rcases eq_or_lt_of_le hP0 with hPz | hPpos
  · rw [← hPz]
    simp only [Real.sqrt_zero, Real.arcsin_zero, mul_zero, Real.sin_zero, zero_pow two_ne_zero]
    rw [ValueAlg.prob_eq_measureProb, ValueAlg.finalState_eq_runValue]
    unfold ampIterateAlg
    dsimp only
    rw [h0 hPz.symm]
    exact hPz.symm
  · rcases eq_or_lt_of_le hP1 with hPo | hPlt1
    · rw [hPo]
      have hsin : Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt 1)) ^ 2 = 1 := by
        rw [Real.sqrt_one, Real.arcsin_one,
          show (2 * (j : ℝ) + 1) * (π / 2) = j * π + π / 2 by ring,
          Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul, neg_one_sq,
          one_pow]
      rw [hsin]
      rw [ValueAlg.prob_eq_measureProb, ValueAlg.finalState_eq_runValue]
      unfold ampIterateAlg
      dsimp only
      rw [h1 hPo, measureProb_smul, norm_pow, norm_neg, norm_one, one_pow, one_pow, one_mul]
      exact hPo
    · rw [ValueAlg.prob_eq_measureProb, ValueAlg.finalState_eq_runValue]
      unfold ampIterateAlg
      dsimp only
      rw [hmid hPpos hPlt1, measureProb]
      set G : Finset (ι × BitString b × A.Work) := univ.filter fun p => good (A.readout p)
      have hcoord (p : ι × BitString b × A.Work) (hp : p ∈ G) :
          ‖((((Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt P)) / Real.sqrt P : ℝ) : ℂ)) •
              projFinset G (A.finalState H) +
            (((Real.cos ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt P)) /
                Real.sqrt (1 - P) : ℝ) : ℂ)) •
              projFinset Gᶜ (A.finalState H)).ofLp p‖ ^ 2 =
          (Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt P)) ^ 2 / P) *
            ‖(A.finalState H).ofLp p‖ ^ 2 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, projFinset, mem_compl, hp,
          not_true_eq_false, ↓reduceIte, mul_zero, add_zero, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hPpos.le]
      rw [sum_congr rfl hcoord, ← mul_sum]
      change (Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt P)) ^ 2 / P) * P = _
      exact div_mul_cancel₀ _ hPpos.ne'

/-- **Unconditional Sub-Event Cancellation Bound**: for EVERY event `E` implying `good`,
`(ampIterateAlg j A good).prob H E ≤ (2 * j + 1)^2 * A.prob H E` regardless of `A.prob H good`! -/
theorem prob_ampIterateAlg_sub_le {α : Type} (j : ℕ) (A : ValueAlg ι D b enc α)
    (good E : α → Prop) [DecidablePred good] [DecidablePred E] (hsub : ∀ a, E a → good a)
    (H : ι → D) :
    (ampIterateAlg j A good).prob H E ≤ ((2 * j + 1 : ℝ) ^ 2) * A.prob H E := by
  classical
  obtain ⟨h0, h1, hmid⟩ := finalState_ampIterateAlg j A good H
  set P := A.prob H good
  have hP0 : 0 ≤ P := A.prob_nonneg H good
  have hP1 : P ≤ 1 := A.prob_le_one H good
  have hge1 : (1 : ℝ) ≤ (2 * (j : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rcases eq_or_lt_of_le hP0 with hPz | hPpos
  · rw [ValueAlg.prob_eq_measureProb, ValueAlg.finalState_eq_runValue]
    unfold ampIterateAlg
    dsimp only
    rw [h0 hPz.symm]
    change A.prob H E ≤ ((2 * (j : ℝ) + 1) ^ 2) * A.prob H E
    nlinarith [A.prob_nonneg H E]
  · rcases eq_or_lt_of_le hP1 with hPo | hPlt1
    · rw [ValueAlg.prob_eq_measureProb, ValueAlg.finalState_eq_runValue]
      unfold ampIterateAlg
      dsimp only
      rw [h1 hPo, measureProb_smul, norm_pow, norm_neg, norm_one, one_pow, one_pow, one_mul]
      change A.prob H E ≤ ((2 * (j : ℝ) + 1) ^ 2) * A.prob H E
      nlinarith [A.prob_nonneg H E]
    · rw [ValueAlg.prob_eq_measureProb, ValueAlg.finalState_eq_runValue]
      unfold ampIterateAlg
      dsimp only
      rw [hmid hPpos hPlt1, measureProb]
      set G : Finset (ι × BitString b × A.Work) := univ.filter fun p => good (A.readout p)
      have hcoord (p : ι × BitString b × A.Work)
          (hp : p ∈ univ.filter fun q => E (A.readout q)) :
          ‖((((Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt P)) / Real.sqrt P : ℝ) : ℂ)) •
              projFinset G (A.finalState H) +
            (((Real.cos ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt P)) /
                Real.sqrt (1 - P) : ℝ) : ℂ)) •
              projFinset Gᶜ (A.finalState H)).ofLp p‖ ^ 2 =
          (Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt P)) ^ 2 / P) *
            ‖(A.finalState H).ofLp p‖ ^ 2 := by
        have hpG : p ∈ G := mem_filter.mpr ⟨mem_univ p, hsub _ (mem_filter.mp hp).2⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, projFinset, mem_compl, hpG,
          not_true_eq_false, ↓reduceIte, mul_zero, add_zero, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hPpos.le]
      rw [sum_congr rfl hcoord, ← mul_sum]
      change (Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt P)) ^ 2 / P) * A.prob H E ≤ _
      refine mul_le_mul_of_nonneg_right ?_ (A.prob_nonneg H E)
      rw [div_le_iff₀ hPpos]
      have hsin := abs_sin_nat_mul_le (2 * j + 1) (Real.arcsin (Real.sqrt P))
      have hsinθ : Real.sin (Real.arcsin (Real.sqrt P)) = Real.sqrt P :=
        Real.sin_arcsin (by linarith [Real.sqrt_nonneg P]) (Real.sqrt_le_one.mpr hPlt1.le)
      rw [hsinθ, abs_of_nonneg (Real.sqrt_nonneg P)] at hsin
      have hsq : |Real.sin (((2 * j + 1 : ℕ) : ℝ) * Real.arcsin (Real.sqrt P))| ^ 2 ≤
          (((2 * j + 1 : ℕ) : ℝ) * Real.sqrt P) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsin 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hPpos.le] at hsq
      push_cast at hsq
      exact hsq

/-! ### Uniform Classical Sampler, Randomized Amplitude Amplification & Coherent Search -/

/-- Zero-query uniform sampler over `Fin M` (`M ≥ 1`). -/
noncomputable def uniformFin [Nonempty ι] (M : ℕ) (hM : 0 < M) : ValueAlg ι D b enc (Fin M) :=
  let i₀ : ι := Classical.arbitrary ι
  { Work := Fin M
    queries := 0
    init := WithLp.toLp 2 fun (i, v, j) =>
      if i = i₀ ∧ v = 0 then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) else 0
    norm_init := by
      have hsq : ‖(WithLp.toLp 2 fun (i, v, j) =>
          if i = i₀ ∧ v = 0 then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) else 0 :
          ValueState ι (BitString b) (Fin M))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        rw [Fintype.sum_eq_single i₀ (fun i hi => by simp [hi])]
        rw [Fintype.sum_prod_type]
        rw [Fintype.sum_eq_single (0 : BitString b) (fun v hv => by simp [hv])]
        simp only [true_and, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg M)]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')
      nlinarith [norm_nonneg (WithLp.toLp 2 fun (i, v, j) =>
        if i = i₀ ∧ v = 0 then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) else 0 :
        ValueState ι (BitString b) (Fin M))]
    unitaries _ := LinearIsometry.id
    readout := fun (_, _, j) => j }

@[simp] theorem queries_uniformFin [Nonempty ι] (M : ℕ) (hM : 0 < M) :
    (uniformFin (ι := ι) (D := D) (b := b) (enc := enc) M hM).queries = 0 := by
  unfold uniformFin; rfl

@[simp] theorem prob_uniformFin_eq [Nonempty ι] (M : ℕ) (hM : 0 < M) (H : ι → D) (j : Fin M) :
    (uniformFin (ι := ι) (D := D) (b := b) (enc := enc) M hM).prob H (· = j) = (M : ℝ)⁻¹ := by
  rw [ValueAlg.prob_eq_measureProb, ValueAlg.finalState_eq_runValue]
  unfold uniformFin
  simp only [runValue, LinearIsometry.id_apply, measureProb, sum_filter]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (Classical.arbitrary ι)
    (fun i hi => by simp [hi])]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (0 : BitString b)
    (fun v hv => by simp [hv])]
  rw [Fintype.sum_eq_single j (fun j' hj' => by simp [hj'])]
  simp [inv_pow, Real.sq_sqrt (Nat.cast_nonneg M)]

/-- **Randomized Amplitude Amplification**: draws `j < J` uniformly via `uniformFin J` and executes
`ampIterateAlg j A good`, making `(2 * J - 1) * A.queries` queries total. -/
noncomputable def randAmpAmp [Nonempty ι] {α : Type}
    (J : ℕ) (hJ : 0 < J) (A : ValueAlg ι D b enc α) (good : α → Prop) [DecidablePred good] :
    ValueAlg ι D b enc α :=
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  (uniformFin J hJ).bind fun j : Fin J => ampIterateAlg j.1 A good

theorem queries_randAmpAmp [Nonempty ι] {α : Type}
    (J : ℕ) (hJ : 0 < J) (A : ValueAlg ι D b enc α) (good : α → Prop) [DecidablePred good] :
    (randAmpAmp J hJ A good).queries ≤ (2 * J - 1) * A.queries := by
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  unfold randAmpAmp
  rw [ValueAlg.queries_bind, queries_uniformFin, zero_add]
  refine Finset.sup_le fun j _ => ?_
  change (2 * j.1 + 1) * A.queries ≤ (2 * J - 1) * A.queries
  exact Nat.mul_le_mul_right A.queries (by omega)

/-- Sub-event cancellation bound for `randAmpAmp`: every sub-event `E ⊆ good` has probability
at most `(2 * J)² * A.prob H E`. -/
theorem prob_randAmpAmp_sub_le [Nonempty ι] {α : Type}
    (J : ℕ) (hJ : 0 < J) (A : ValueAlg ι D b enc α) (good E : α → Prop)
    [DecidablePred good] [DecidablePred E] (hsub : ∀ a, E a → good a) (H : ι → D) :
    (randAmpAmp J hJ A good).prob H E ≤ ((2 * (J : ℝ)) ^ 2) * A.prob H E := by
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  unfold randAmpAmp
  rw [ValueAlg.prob_bind]
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  calc ∑ j : Fin J, (uniformFin J hJ).prob H (· = j) * (ampIterateAlg j.1 A good).prob H E
      = ∑ j : Fin J, (J : ℝ)⁻¹ * (ampIterateAlg j.1 A good).prob H E := by
        refine sum_congr rfl fun j _ => by rw [prob_uniformFin_eq]
    _ ≤ ∑ j : Fin J, (J : ℝ)⁻¹ * (((2 * (j.1 : ℝ) + 1) ^ 2) * A.prob H E) := by
        refine sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (prob_ampIterateAlg_sub_le j.1 A good E hsub H) (by positivity)
    _ ≤ ∑ _j : Fin J, (J : ℝ)⁻¹ * (((2 * (J : ℝ)) ^ 2) * A.prob H E) := by
        refine sum_le_sum fun j _ => ?_
        have hj : (2 * (j.1 : ℝ) + 1) ≤ 2 * (J : ℝ) := by
          have : j.1 + 1 ≤ J := j.2
          have : (j.1 : ℝ) + 1 ≤ J := by exact_mod_cast this
          linarith
        have hsq : (2 * (j.1 : ℝ) + 1) ^ 2 ≤ (2 * (J : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hj 2
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsq (A.prob_nonneg H E)) (by positivity)
    _ = ((2 * (J : ℝ)) ^ 2) * A.prob H E := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hJ'.ne', one_mul]

/-- Completeness of `randAmpAmp`: whenever `J ≥ 10`, `1 / (2 * M) ≤ A.prob H good`, and
`4 * √M ≤ J`, the amplified probability of `good` is at least `32 / 100`. -/
theorem prob_randAmpAmp_good_ge [Nonempty ι] {α : Type}
    {J M : ℕ} (hJ10 : 10 ≤ J) (hM : 0 < M)
    (hJM : 4 * Real.sqrt M ≤ J)
    (A : ValueAlg ι D b enc α) (good : α → Prop) [DecidablePred good] (H : ι → D)
    (hP_lo : (1 : ℝ) / (2 * M) ≤ A.prob H good) :
    (32 / 100 : ℝ) ≤ (randAmpAmp J (by omega) A good).prob H good := by
  have hJpos : 0 < J := by omega
  have : Nonempty (Fin J) := ⟨⟨0, hJpos⟩⟩
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.mpr hJpos
  unfold randAmpAmp
  rw [ValueAlg.prob_bind]
  set P := A.prob H good
  set θ := Real.arcsin (Real.sqrt P)
  have hsum_eq :
      ∑ j : Fin J,
        (uniformFin (ι := ι) (D := D) (b := b) (enc := enc) J hJpos).prob H (· = j) *
          (ampIterateAlg j.1 A good).prob H good =
        avgSinSq J θ := by
    simp only [prob_uniformFin_eq, prob_ampIterateAlg_good]
    rw [← mul_sum, inv_mul_eq_div, Fin.sum_univ_eq_sum_range (fun j => Real.sin ((2 * ↑j +
      1) * θ) ^ 2)]
    rfl
  rw [hsum_eq]
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP_lo
  have hP1 : P ≤ 1 := A.prob_le_one H good
  have hθ_le : θ ≤ π / 2 := Real.arcsin_le_pi_div_two _
  by_cases hhigh : π / 4 ≤ θ
  · exact avgSinSq_ge_of_ge_pi_div_four hJ10 hhigh hθ_le
  · push Not at hhigh
    have hsinθ : Real.sin θ = Real.sqrt P :=
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg P]) (Real.sqrt_le_one.mpr hP1)
    have hcosθ : Real.cos θ = Real.sqrt (1 - P) := by
      rw [show θ = Real.arcsin (Real.sqrt P) from rfl, Real.cos_arcsin, Real.sq_sqrt hP0.le]
    have hP_half : P ≤ 1 / 2 := by
      have hsin_lt : Real.sin θ ≤ Real.sin (π / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.arcsin_nonneg.mpr (Real.sqrt_nonneg P), Real.pi_pos])
          (by linarith [Real.pi_pos]) hhigh.le
      rw [hsinθ, Real.sin_pi_div_four] at hsin_lt
      have hsq : Real.sqrt P ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg P) hsin_lt 2
      rw [Real.sq_sqrt hP0.le, div_pow, Real.sq_sqrt zero_le_two] at hsq
      linarith
    have hsin2θ_ge : 1 / Real.sqrt M ≤ Real.sin (2 * θ) := by
      rw [Real.sin_two_mul, hsinθ, hcosθ]
      have hsq : (1 / Real.sqrt M) ^ 2 ≤ (2 * Real.sqrt P * Real.sqrt (1 - P)) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg M), mul_pow, mul_pow,
          Real.sq_sqrt hP0.le, Real.sq_sqrt (by linarith)]
        have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
        have h2M : 1 / (M : ℝ) ≤ 2 * P := by
          rw [div_le_iff₀ (by positivity)] at hP_lo
          rw [div_le_iff₀ hM_pos]
          linarith
        nlinarith
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    have hsin2θ_pos : 0 < Real.sin (2 * θ) := lt_of_lt_of_le (by positivity) hsin2θ_ge
    have hJsin : (4 : ℝ) ≤ (J : ℝ) * Real.sin (2 * θ) := by
      calc (4 : ℝ) = (4 * Real.sqrt M) * (1 / Real.sqrt M) := by
            have hsM : (0 : ℝ) < Real.sqrt M := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
            field_simp [hsM.ne']
        _ ≤ (J : ℝ) * Real.sin (2 * θ) := by gcongr
    have hle := le_sum_sin_sq θ J hsin2θ_pos
    rw [avgSinSq_eq_div_sum, le_div_iff₀ hJ']
    have hinv : 1 / (4 * Real.sin (2 * θ)) ≤ (J : ℝ) / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

/-- Repeat a `ValueAlg` up to `R` independent times via `ValueAlg.bind`, returning the first
outcome `a` satisfying `good a`, or `none` if none of the `R` trials satisfied `good`. -/
noncomputable def repeatFind [Nonempty ι] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (A : ValueAlg ι D b enc α) (good : α → Prop) [DecidablePred good] :
    ℕ → ValueAlg ι D b enc (Option α)
  | 0 => ValueAlg.pure none
  | R + 1 =>
    A.bind fun a =>
      if good a then ValueAlg.pure (some a) else repeatFind A good R

theorem queries_repeatFind [Nonempty ι] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (A : ValueAlg ι D b enc α) (good : α → Prop) [DecidablePred good] (R : ℕ) :
    (repeatFind A good R).queries ≤ R * A.queries := by
  induction R with
  | zero => simp [repeatFind]
  | succ R ih =>
    rw [repeatFind, ValueAlg.queries_bind]
    have hsup : (univ.sup fun a : α =>
        (if good a then ValueAlg.pure (ι := ι) (D := D) (b := b) (enc := enc) (some a)
          else repeatFind A good R).queries) ≤ R * A.queries := by
      refine Finset.sup_le fun a _ => ?_
      split_ifs
      · simp
      · exact ih
    have : (R + 1) * A.queries = A.queries + R * A.queries := by ring
    omega

/-- Probability that `repeatFind` returns `none` is `(1 - A.prob H good)^R`. -/
theorem prob_repeatFind_none [Nonempty ι] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (A : ValueAlg ι D b enc α) (good : α → Prop) [DecidablePred good] (R : ℕ) (H : ι → D) :
    (repeatFind A good R).prob H (· = none) = (1 - A.prob H good) ^ R := by
  induction R with
  | zero => simp [repeatFind]
  | succ R ih =>
    rw [repeatFind, ValueAlg.prob_bind]
    have hterm (a : α) :
        (if good a then ValueAlg.pure (ι := ι) (D := D) (b := b) (enc := enc) (some a)
          else repeatFind A good R).prob H (· = none) =
        if good a then 0 else (1 - A.prob H good) ^ R := by
      split_ifs with h
      · simp
      · exact ih
    simp_rw [hterm]
    have hsum :
        ∑ a : α, A.prob H (· = a) * (if good a then 0 else (1 - A.prob H good) ^ R) =
          (∑ a ∈ univ.filter (fun a => ¬ good a), A.prob H (· = a)) *
            (1 - A.prob H good) ^ R := by
      rw [sum_mul, sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : good a <;> simp [h]
    rw [hsum, ← A.prob_eq_sum_pointwise H (fun a => ¬ good a), A.prob_compl, pow_succ']

/-- Union bound on bad outcomes of `repeatFind`: for any `Bad : α → Prop`,
`prob (∃ a, o = some a ∧ Bad a) ≤ R * A.prob H (fun a => good a ∧ Bad a)`. -/
theorem prob_repeatFind_bad_le [Nonempty ι] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (A : ValueAlg ι D b enc α) (good Bad : α → Prop) [DecidablePred good] [DecidablePred Bad]
    (R : ℕ) (H : ι → D) :
    (repeatFind A good R).prob H (fun o => ∃ a, o = some a ∧ Bad a) ≤
      (R : ℝ) * A.prob H (fun a => good a ∧ Bad a) := by
  induction R with
  | zero => simp [repeatFind]
  | succ R ih =>
    rw [repeatFind, ValueAlg.prob_bind]
    have hterm (a : α) :
        (if good a then ValueAlg.pure (ι := ι) (D := D) (b := b) (enc := enc) (some a)
          else repeatFind A good R).prob H (fun o => ∃ x, o = some x ∧ Bad x) ≤
        (if good a ∧ Bad a then 1 else 0) +
          (if ¬ good a then (R : ℝ) * A.prob H (fun x => good x ∧ Bad x) else 0) := by
      by_cases hg : good a
      · simp only [hg, ↓reduceIte, ValueAlg.prob_pure, Option.some.injEq, exists_eq_left',
          true_and, not_true_eq_false, add_zero]
        exact le_rfl
      · simp only [hg, ↓reduceIte, false_and, not_false_eq_true, zero_add]
        exact ih
    calc ∑ a : α, A.prob H (· = a) *
            (if good a then ValueAlg.pure (some a) else repeatFind A good R).prob H
              (fun o => ∃ x, o = some x ∧ Bad x)
        ≤ ∑ a : α, A.prob H (· = a) *
            ((if good a ∧ Bad a then 1 else 0) +
              (if ¬ good a then (R : ℝ) * A.prob H (fun x => good x ∧ Bad x) else 0)) := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hterm a) (A.prob_nonneg H _)
      _ = (∑ a : α, A.prob H (· = a) * (if good a ∧ Bad a then 1 else 0)) +
          (∑ a : α, A.prob H (· = a) *
            (if ¬ good a then (R : ℝ) * A.prob H (fun x => good x ∧ Bad x) else 0)) := by
          simp_rw [mul_add, sum_add_distrib]
      _ = A.prob H (fun a => good a ∧ Bad a) +
          A.prob H (fun a => ¬ good a) * ((R : ℝ) * A.prob H (fun x => good x ∧ Bad x)) := by
          congr 1
          · rw [A.prob_eq_sum_pointwise H (fun a => good a ∧ Bad a), sum_filter]
            refine sum_congr rfl fun a _ => by split_ifs <;> ring
          · rw [A.prob_eq_sum_pointwise H (fun a => ¬ good a), sum_filter, sum_mul]
            refine sum_congr rfl fun a _ => by split_ifs <;> ring
      _ ≤ A.prob H (fun a => good a ∧ Bad a) +
          1 * ((R : ℝ) * A.prob H (fun x => good x ∧ Bad x)) := by
          have h1 : A.prob H (fun a => ¬ good a) ≤ 1 := A.prob_le_one H _
          have h2 : 0 ≤ (R : ℝ) * A.prob H (fun x => good x ∧ Bad x) :=
            mul_nonneg (Nat.cast_nonneg R) (A.prob_nonneg H _)
          nlinarith
      _ = ((R + 1 : ℕ) : ℝ) * A.prob H (fun a => good a ∧ Bad a) := by push_cast; ring

/-- Iteration bound `J` for `searchSubroutine` over `M` indices. -/
@[expose] def searchAmpBound (M : ℕ) : ℕ := max 10 (4 * (Nat.sqrt M + 1))

/-- Outer repetition count `R` for `searchSubroutine` achieving completeness failure `≤ δ / 2`. -/
noncomputable def searchReps (δ : ℝ) : ℕ := Nat.ceil (4 * (Real.log (2 / δ) + 1))

theorem le_searchReps (δ : ℝ) : 4 * (Real.log (2 / δ) + 1) ≤ (searchReps δ : ℝ) :=
  Nat.le_ceil _

theorem searchReps_lt {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (searchReps δ : ℝ) < 4 * (Real.log (2 / δ) + 1) + 1 := by
  unfold searchReps
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  exact Nat.ceil_lt_add_one (by positivity)

/-- **High-Probability Coherent Search Over Bounded-Error Quantum Subroutines**:
Given `M ≥ 1` unitary `ValueAlg` subroutines `B : Fin M → ValueAlg ι D b enc Bool`, searches for
an index `i : Fin M` where `B i` outputs `true`, returning `Option (Fin M)`. -/
noncomputable def searchSubroutine [Nonempty ι] (M : ℕ) (hM : 0 < M)
    (B : Fin M → ValueAlg ι D b enc Bool) (δ : ℝ) : ValueAlg ι D b enc (Option (Fin M)) :=
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let prep : ValueAlg ι D b enc (Fin M × Bool) :=
    (uniformFin M hM).bind fun i => (B i).map (fun ans => (i, ans))
  let J := searchAmpBound M
  have hJ : 0 < J := by unfold J searchAmpBound; omega
  let amp := randAmpAmp J hJ prep (fun p => p.2 = true)
  (repeatFind amp (fun p => p.2 = true) (searchReps δ)).map (Option.map Prod.fst)

theorem queries_searchSubroutine [Nonempty ι] (M : ℕ) (hM : 0 < M)
    (B : Fin M → ValueAlg ι D b enc Bool) (δ : ℝ) :
    (searchSubroutine M hM B δ).queries ≤
      searchReps δ * (2 * searchAmpBound M - 1) * (univ.sup fun i : Fin M => (B i).queries) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  unfold searchSubroutine
  simp only [ValueAlg.queries_map]
  have h1 := queries_repeatFind
    (randAmpAmp (searchAmpBound M) (by unfold searchAmpBound; omega)
      ((uniformFin M hM).bind fun i => (B i).map fun ans => (i, ans))
      (fun p => p.2 = true))
    (fun p => p.2 = true) (searchReps δ)
  have h2 := queries_randAmpAmp (searchAmpBound M) (by unfold searchAmpBound; omega)
    ((uniformFin M hM).bind fun i => (B i).map fun ans => (i, ans))
    (fun p => p.2 = true)
  have h3 : ((uniformFin (ι := ι) (D := D) (b := b) (enc := enc) M hM).bind
      fun i => (B i).map fun ans => (i, ans)).queries =
      univ.sup fun i : Fin M => (B i).queries := by
    rw [ValueAlg.queries_bind, queries_uniformFin, zero_add]
    simp only [ValueAlg.queries_map]
  rw [h3] at h2
  calc _ ≤ searchReps δ * _ := h1
    _ ≤ searchReps δ * ((2 * searchAmpBound M - 1) * univ.sup fun i : Fin M => (B i).queries) :=
      Nat.mul_le_mul_left _ h2
    _ = _ := by ring

/-- **Master Specification of `searchSubroutine`**:
1. **Bad-output bound**: if every `i` with `Bad i` has `(B i).prob H (· = true) ≤ ε`, then
   `searchSubroutine` outputs `some i` with `Bad i` with probability at most
   `searchReps δ * (2 * searchAmpBound M)² * ε`.
2. **Completeness**: if some `i₀` has `1 / 2 ≤ (B i₀).prob H (· = true)`, then `searchSubroutine`
   outputs `none` with probability at most `δ / 2`. -/
theorem searchSubroutine_spec [Nonempty ι] {M : ℕ} (hM : 0 < M)
    (B : Fin M → ValueAlg ι D b enc Bool) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (H : ι → D) :
    (∀ (Bad : Fin M → Prop) [DecidablePred Bad] (ε : ℝ), 0 ≤ ε →
      (∀ i, Bad i → (B i).prob H (· = true) ≤ ε) →
      (searchSubroutine M hM B δ).prob H (fun o => ∃ i, o = some i ∧ Bad i) ≤
        (searchReps δ : ℝ) * ((2 * (searchAmpBound M : ℝ)) ^ 2) * ε) ∧
    ((∃ i₀ : Fin M, (1 / 2 : ℝ) ≤ (B i₀).prob H (· = true)) →
      (searchSubroutine M hM B δ).prob H (· = none) ≤ δ / 2) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let prep : ValueAlg ι D b enc (Fin M × Bool) :=
    (uniformFin M hM).bind fun i => (B i).map (fun ans => (i, ans))
  set J := searchAmpBound M
  have hJ10 : 10 ≤ J := le_max_left _ _
  have hJpos : 0 < J := by omega
  have hJM : 4 * Real.sqrt M ≤ J := by
    have h1 : (4 * (Nat.sqrt M + 1) : ℕ) ≤ J := le_max_right _ _
    have h2 : Real.sqrt M ≤ (Nat.sqrt M : ℝ) + 1 := by
      have hlt : M < (Nat.sqrt M + 1) ^ 2 := Nat.lt_succ_sqrt' M
      have hlt' : (M : ℝ) ≤ ((Nat.sqrt M + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlt.le
      calc Real.sqrt M ≤ Real.sqrt (((Nat.sqrt M + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hlt'
        _ = (Nat.sqrt M : ℝ) + 1 := by rw [Real.sqrt_sq (by positivity)]; push_cast; ring
    have h1' : 4 * ((Nat.sqrt M : ℝ) + 1) ≤ J := by exact_mod_cast h1
    linarith
  let amp := randAmpAmp J hJpos prep (fun p => p.2 = true)
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨?_, ?_⟩
  · -- Part 1: Bad-output bound.
    intro Bad _ ε hε hBad
    have hmap_eq :
        (searchSubroutine M hM B δ).prob H (fun o => ∃ i, o = some i ∧ Bad i) =
          (repeatFind amp (fun p => p.2 = true) (searchReps δ)).prob H
            (fun o => ∃ p, o = some p ∧ Bad p.1) := by
      unfold searchSubroutine
      rw [ValueAlg.prob_map]
      congr 1
      funext o
      cases o with
      | none => simp
      | some p => simp
    rw [hmap_eq]
    have h1 := prob_repeatFind_bad_le amp (fun p => p.2 = true) (fun p => Bad p.1)
      (searchReps δ) H
    have h2 := prob_randAmpAmp_sub_le J hJpos prep (fun p => p.2 = true)
      (fun p => p.2 = true ∧ Bad p.1) (fun _ h => h.1) H
    have hprep_bad : prep.prob H (fun p => p.2 = true ∧ Bad p.1) ≤ ε := by
      dsimp only [prep]
      rw [ValueAlg.prob_bind]
      calc ∑ i : Fin M, (uniformFin M hM).prob H (· = i) *
              ((B i).map fun ans => (i, ans)).prob H (fun p => p.2 = true ∧ Bad p.1)
          = ∑ i : Fin M, (M : ℝ)⁻¹ *
              (if Bad i then (B i).prob H (· = true) else 0) := by
            refine sum_congr rfl fun i _ => ?_
            rw [prob_uniformFin_eq, ValueAlg.prob_map]
            congr 1
            by_cases hi : Bad i
            · simp [hi]
            · simp [hi, ValueAlg.prob_eq_measureProb, measureProb]
        _ ≤ ∑ _i : Fin M, (M : ℝ)⁻¹ * ε := by
            refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            by_cases hi : Bad i
            · simp [hi, hBad i hi]
            · simp [hi, hε]
        _ = ε := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ hM'.ne', one_mul]
    calc _ ≤ (searchReps δ : ℝ) * amp.prob H (fun p => p.2 = true ∧ Bad p.1) := h1
      _ ≤ (searchReps δ : ℝ) * (((2 * (J : ℝ)) ^ 2) * prep.prob H (fun p => p.2 = true ∧
        Bad p.1)) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ ≤ (searchReps δ : ℝ) * (((2 * (J : ℝ)) ^ 2) * ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprep_bad (sq_nonneg _))
            (Nat.cast_nonneg _)
      _ = _ := by ring
  · -- Part 2: Completeness bound.
    rintro ⟨i₀, hi₀⟩
    have hmap_none :
        (searchSubroutine M hM B δ).prob H (· = none) =
          (repeatFind amp (fun p => p.2 = true) (searchReps δ)).prob H (· = none) := by
      unfold searchSubroutine
      rw [ValueAlg.prob_map]
      congr 1
      funext o
      cases o <;> simp
    rw [hmap_none, prob_repeatFind_none]
    have hprep_ge : (1 : ℝ) / (2 * M) ≤ prep.prob H (fun p => p.2 = true) := by
      dsimp only [prep]
      rw [ValueAlg.prob_bind]
      calc (1 : ℝ) / (2 * M)
          = (M : ℝ)⁻¹ * (1 / 2) := by ring
        _ ≤ (M : ℝ)⁻¹ * (B i₀).prob H (· = true) := mul_le_mul_of_nonneg_left hi₀ (by positivity)
        _ = (uniformFin M hM).prob H (· = i₀) *
              ((B i₀).map fun ans => (i₀, ans)).prob H (fun p => p.2 = true) := by
            rw [prob_uniformFin_eq, ValueAlg.prob_map]
        _ ≤ ∑ i : Fin M, (uniformFin M hM).prob H (· = i) *
              ((B i).map fun ans => (i, ans)).prob H (fun p => p.2 = true) :=
            single_le_sum
              (f := fun i : Fin M => (uniformFin M hM).prob H (· = i) *
                ((B i).map fun ans => (i, ans)).prob H (fun p => p.2 = true))
              (fun i _ => mul_nonneg ((uniformFin M hM).prob_nonneg H _)
                (((B i).map fun ans => (i, ans)).prob_nonneg H _)) (mem_univ i₀)
    have hamp_ge : (32 / 100 : ℝ) ≤ amp.prob H (fun p => p.2 = true) :=
      prob_randAmpAmp_good_ge hJ10 hM hJM prep (fun p => p.2 = true) H hprep_ge
    have hR_ge : 4 * (Real.log (2 / δ) + 1) ≤ (searchReps δ : ℝ) := Nat.le_ceil _
    have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
    have hbase : 1 - amp.prob H (fun p => p.2 = true) ≤ Real.exp (-(32 / 100 : ℝ)) := by
      have h1 := Real.add_one_le_exp (-(32 / 100 : ℝ))
      linarith
    calc (1 - amp.prob H (fun p => p.2 = true)) ^ searchReps δ
        ≤ Real.exp (-(32 / 100 : ℝ)) ^ searchReps δ :=
          pow_le_pow_left₀ (by linarith [amp.prob_le_one H (fun p => p.2 = true)]) hbase _
      _ = Real.exp (-((searchReps δ : ℝ) * (32 / 100))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (2 / δ)) := by
          refine Real.exp_le_exp.mpr ?_
          linarith
      _ = δ / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

end AmpAmpCore

end Papers.arxiv_2507_13885
