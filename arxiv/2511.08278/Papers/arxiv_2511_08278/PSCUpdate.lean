module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Haobo Jia, Zhuqing Jia, "Robust
   Dynamic Coded Distributed Storage with Partially Storage Constrained Servers",
   arXiv:2511.08278 (v1), https://arxiv.org/abs/2511.08278v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_08278/README.md.
-/

public import Papers.arxiv_2511_08278.PSCRead

/-!
# Partially Storage-Constrained Cauchy-Staircase Update and Trajectory Achievability

Operational probability-space construction of the heterogeneous Cauchy-staircase update operations
and infinite-horizon trajectories (`PSCParams`, $S < K_c$) under standard Lean axioms, proving
exact achievability of the update threshold $R_u = N - \Omega + X$, the upload linear-programming
bound `minUploadLP`, simultaneous per-slot read/update optimality, $\Omega$-security, and the
unconstrained server storage bound (`arXiv:2511.08278v1`,
`rdcds.tex`).

## Main declarations

- **Heterogeneous update alphabet and randomness**: `PSCUpdateCase2Ul`, `PSCUpdateCase1SecRaw`,
  `PSCUpdateCase2Sec₁Raw`, `PSCUpdateCase2Sec₂Raw`, `PSCUpdateCase2SecRaw`, `PSCUpdateSecRaw`,
  `PSCUpdateRand`, `pscStepNoise`, `pscStepNoise_fst`, `pscStepState_props`.
- **Single-step operational update achievability**: `pscUpdateStep_exists`,
  `psc_hasUpdateThreshold`.
- **Infinite-horizon trajectory achievability**: `psc_trajectory_achievability`.

## Source correspondence

In `rdcds.tex` (`arXiv:2511.08278v1`):
- Section V-B (`Execution of the Update Operation`, Cases 1 and 2): `PSCUpdateCase2Ul`,
  `PSCUpdateRand`, `pscStepNoise`, `pscUpdateStep_exists`, and `psc_hasUpdateThreshold`.
- Section III & Section V-B (joint infinite-horizon operational achievability for $S < K_c$):
  `psc_trajectory_achievability`.

## Formalization Notes

None in this operational wrapper; all Section V-B algebraic and LP errata are resolved in
`Papers/arxiv_2511_08278/LPBounds.lean`, `Papers/arxiv_2511_08278/AlgebraicUpdate.lean`, and
`README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2511_08278

universe u v

/-! ### 1. Update Alphabets, Per-Step Randomness, and Additive State Transition -/

section UpdateTypes

/-- Upload alphabet at server `n` in heterogeneous Update Case 2. -/
@[ext]
structure PSCUpdateCase2Ul (hp : PSCParams) (F : Type u)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (n : Fin hp.toRDCDSParams.N) : Type u where
  /-- Uploaded primary staircase increment vector. -/
  ul₁ : PSCPrimaryVec hp F
  /-- Uploaded active secondary staircase increment blocks (present when `S ≤ n`). -/
  ul₂ : ¬ n.1 < hp.toRDCDSParams.S →
    (Fin (pscCase2P hp D X) → ∀ k : Fin (pscCase2G₂ hp D X),
      Fin (hp.γ' ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩) → F)

/-- `Fintype` instance for `PSCUpdateCase2Ul`, induced from its primary and secondary blocks. -/
instance instFintypePSCUpdateCase2Ul (hp : PSCParams) (F : Type u) [Fintype F]
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (n : Fin hp.toRDCDSParams.N) : Fintype (PSCUpdateCase2Ul hp F D X hDX n) :=
  Fintype.ofEquiv (PSCPrimaryVec hp F × (¬ n.1 < hp.toRDCDSParams.S →
      (Fin (pscCase2P hp D X) → ∀ k : Fin (pscCase2G₂ hp D X),
        Fin (hp.γ' ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩) → F)))
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun u ↦ (u.ul₁, u.ul₂), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Nonempty` instance for `PSCUpdateCase2Ul` when the base alphabet `F` is nonempty. -/
instance instNonemptyPSCUpdateCase2Ul (hp : PSCParams) (F : Type u) [Nonempty F]
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (n : Fin hp.toRDCDSParams.N) : Nonempty (PSCUpdateCase2Ul hp F D X hDX n) :=
  ⟨⟨Classical.arbitrary _, fun _ ↦ Classical.arbitrary _⟩⟩

/-- Discrete (`⊤`) measurable space on `PSCUpdateCase2Ul`. -/
instance instMeasurableSpacePSCUpdateCase2Ul (hp : PSCParams) (F : Type u)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (n : Fin hp.toRDCDSParams.N) : MeasurableSpace (PSCUpdateCase2Ul hp F D X hDX n) := ⊤

/-- Singletons are measurable under the discrete measurable space on `PSCUpdateCase2Ul`. -/
instance instMeasurableSingletonClassPSCUpdateCase2Ul (hp : PSCParams) (F : Type u)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (n : Fin hp.toRDCDSParams.N) :
    MeasurableSingletonClass (PSCUpdateCase2Ul hp F D X hDX n) := ⟨fun _ ↦ trivial⟩

/-- Measurable raw security-noise tuple for heterogeneous Update Case 1. -/
abbrev PSCUpdateCase1SecRaw (hp : PSCParams) (F : Type u)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r) :=
  ∀ j : Fin (pscCase1G₁ hp D X),
    Fin X → Fin (hp.γ ⟨j.1, j.2.trans_le (pscCase1G₁_le hp hCase1)⟩) → F

/-- Measurable raw primary security-noise tuple for heterogeneous Update Case 2. -/
abbrev PSCUpdateCase2Sec₁Raw (hp : PSCParams) (F : Type u) (X : ℕ) :=
  ∀ j : Fin hp.G₁, Fin X → Fin (hp.γ j) → F

/-- Measurable raw secondary security-noise tuple for heterogeneous Update Case 2. -/
abbrev PSCUpdateCase2Sec₂Raw (hp : PSCParams) (F : Type u)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :=
  Fin (pscCase2P hp D X) → ∀ k : Fin (pscCase2G₂ hp D X),
    Fin X → Fin (hp.γ' ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩) → F

/-- Combined measurable raw security-noise space for heterogeneous Update Case 2. -/
abbrev PSCUpdateCase2SecRaw (hp : PSCParams) (F : Type u)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :=
  PSCUpdateCase2Sec₁Raw hp F X × PSCUpdateCase2Sec₂Raw hp F D X hDX

/-- Unified per-step update security-noise space for `PSCParams`, dispatching between Case 1
(`D.card + X + K_c ≤ R_r`) and Case 2 (`R_r < D.card + X + K_c`). -/
def PSCUpdateSecRaw (hp : PSCParams) (F : Type u)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) : Type u :=
  if h : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r then
    PSCUpdateCase1SecRaw hp F D X h
  else
    PSCUpdateCase2SecRaw hp F D X hDX

/-- Equivalence identifying `PSCUpdateSecRaw` with `PSCUpdateCase1SecRaw` in Case 1. -/
def pscUpdateSecRawCase1Equiv (hp : PSCParams) (F : Type u)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r) :
    PSCUpdateSecRaw hp F D X hDX ≃ PSCUpdateCase1SecRaw hp F D X hCase1 :=
  Equiv.cast (dite_eq_left hCase1)

/-- Equivalence identifying `PSCUpdateSecRaw` with `PSCUpdateCase2SecRaw` in Case 2. -/
def pscUpdateSecRawCase2Equiv (hp : PSCParams) (F : Type u)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (hCase2 : ¬ D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r) :
    PSCUpdateSecRaw hp F D X hDX ≃ PSCUpdateCase2SecRaw hp F D X hDX :=
  Equiv.cast (dite_eq_right hCase2)

/-- `Fintype` instance for `PSCUpdateSecRaw`, dispatching by update case. -/
instance instFintypePSCUpdateSecRaw (hp : PSCParams) (F : Type u) [Fintype F]
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :
    Fintype (PSCUpdateSecRaw hp F D X hDX) :=
  if h : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r then
    Fintype.ofEquiv _ (pscUpdateSecRawCase1Equiv hp F D X hDX h).symm
  else
    Fintype.ofEquiv _ (pscUpdateSecRawCase2Equiv hp F D X hDX h).symm

/-- `Nonempty` instance for `PSCUpdateSecRaw` when the base alphabet `F` is nonempty. -/
instance instNonemptyPSCUpdateSecRaw (hp : PSCParams) (F : Type u) [Nonempty F]
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :
    Nonempty (PSCUpdateSecRaw hp F D X hDX) :=
  if h : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r then
    ⟨(pscUpdateSecRawCase1Equiv hp F D X hDX h).symm (Classical.arbitrary _)⟩
  else
    ⟨(pscUpdateSecRawCase2Equiv hp F D X hDX h).symm (Classical.arbitrary _)⟩

/-- Discrete (`⊤`) measurable space on `PSCUpdateSecRaw`. -/
instance instMeasurableSpacePSCUpdateSecRaw (hp : PSCParams) (F : Type u)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :
    MeasurableSpace (PSCUpdateSecRaw hp F D X hDX) := ⊤

/-- Singletons are measurable under the discrete measurable space on `PSCUpdateSecRaw`. -/
instance instMeasurableSingletonClassPSCUpdateSecRaw (hp : PSCParams) (F : Type u)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :
    MeasurableSingletonClass (PSCUpdateSecRaw hp F D X hDX) := ⟨fun _ ↦ trivial⟩

/-- Unified per-step update randomness space `(Δ, Z_sec)` for `PSCParams`. -/
abbrev PSCUpdateRand (hp : PSCParams) (F : Type u)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) : Type u :=
  (Fin hp.toRDCDSParams.L → F) × PSCUpdateSecRaw hp F D X hDX

/-- Deterministic update noise map `(Δ, Z_sec) ↦ (Δ, (Z₁_upd, Z₂_upd))` into `PSCStateSpace`. -/
def pscStepNoise (hp : PSCParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (u : PSCUpdateRand hp F D X hDX) : PSCStateSpace hp F :=
  if hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r then
    let Z₁_sec : Case1SecNoise hp D X hCase1 F :=
      fun j ↦ Matrix.of (pscUpdateSecRawCase1Equiv hp F D X hDX hCase1 u.2 j)
    let noise := pscUpdateCase1Noise hp cn hB D X hCase1 (u.1 ∘ Fin.cast hL.symm) Z₁_sec
    (u.1, (ofFullNoise₁ hp noise.1, ofFullNoise₂ hp noise.2))
  else
    let Z_raw := pscUpdateSecRawCase2Equiv hp F D X hDX hCase1 u.2
    let Z₁_sec : SecNoise₁ hp X F := fun j ↦ Matrix.of (Z_raw.1 j)
    let Z₂_sec : SecNoise₂ hp D X hDX F := fun i k ↦ Matrix.of (Z_raw.2 i k)
    let noise := pscUpdateCase2Noise hp cn hB D X hDX (u.1 ∘ Fin.cast hL.symm) Z₁_sec Z₂_sec
    (u.1, (ofFullNoise₁ hp noise.1, ofFullNoise₂ hp noise.2))

/-- The message-increment coordinate of `pscStepNoise` equals `u.1`. -/
@[simp]
lemma pscStepNoise_fst (hp : PSCParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (u : PSCUpdateRand hp F D X hDX) :
    (pscStepNoise hp cn hB hL D X hDX u).1 = u.1 := by
  dsimp only [pscStepNoise]; split_ifs <;> rfl

/-- Adding an independent `pscStepNoise ∘ U` preserves measurability and uniformity of `S₀` on
`PSCStateSpace hp F`. -/
theorem pscStepState_props (hp : PSCParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (S₀ : Ω → PSCStateSpace hp F) (U : Ω → PSCUpdateRand hp F D X hDX)
    (hS₀_meas : Measurable S₀) (hU_meas : Measurable U)
    (hS₀_unif : P.map S₀ = (PMF.uniformFintype (PSCStateSpace hp F)).toMeasure)
    (hindep : S₀ ⟂ᵢ[P] U) :
    let S₁ : Ω → PSCStateSpace hp F := fun ω ↦ S₀ ω + pscStepNoise hp cn hB hL D X hDX (U ω)
    Measurable S₁ ∧ P.map S₁ = (PMF.uniformFintype (PSCStateSpace hp F)).toMeasure := by
  intro S₁
  have hS₁_meas : Measurable S₁ :=
    (measurable_of_finite_singleton
      (fun p : PSCStateSpace hp F × PSCUpdateRand hp F D X hDX ↦
        p.1 + pscStepNoise hp cn hB hL D X hDX p.2)).comp (hS₀_meas.prodMk hU_meas)
  let N_upd : Ω → PSCStateSpace hp F := fun ω ↦ pscStepNoise hp cn hB hL D X hDX (U ω)
  have hN_meas : Measurable N_upd :=
    (measurable_of_finite_singleton (pscStepNoise hp cn hB hL D X hDX)).comp hU_meas
  have hind_pair : (fun ω ↦ ((), N_upd ω)) ⟂ᵢ[P] S₀ :=
    hindep.symm.comp
      (measurable_of_finite_singleton
        (fun u : PSCUpdateRand hp F D X hDX ↦ ((), pscStepNoise hp cn hB hL D X hDX u)))
      measurable_id
  have hotp := map_add_and_indepFun_of_uniform_indepFun
    (measurable_const (a := ())).aemeasurable hN_meas.aemeasurable hS₀_meas.aemeasurable
    hS₀_unif hind_pair
  have hcomm : (fun ω ↦ N_upd ω + S₀ ω) = S₁ := funext fun ω ↦ add_comm (N_upd ω) (S₀ ω)
  exact ⟨hS₁_meas, hcomm ▸ hotp.1⟩

end UpdateTypes

/-! ### 2. Single-Step Update Achievability and Update Threshold -/

section SingleStepUpdate

private lemma pscEncodeStor_add_stor₁ (hp : PSCParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (s₀ s₁ : PSCStateSpace hp F) (n : Fin hp.toRDCDSParams.N)
    (j : Fin hp.G₁) (col : Fin (hp.γ j)) :
    (pscEncodeStor hp cn hB hL (s₀ + s₁).1 (s₀ + s₁).2.1 (s₀ + s₁).2.2 n).stor₁ j col =
      (pscEncodeStor hp cn hB hL s₀.1 s₀.2.1 s₀.2.2 n).stor₁ j col +
        (pscEncodeStor hp cn hB hL s₁.1 s₁.2.1 s₁.2.2 n).stor₁ j col := by
  have hW : (s₀ + s₁).1 ∘ Fin.cast hL.symm =
      (s₀.1 ∘ Fin.cast hL.symm) + (s₁.1 ∘ Fin.cast hL.symm) := rfl
  rw [pscEncodeStor_stor₁, pscEncodeStor_stor₁, pscEncodeStor_stor₁, hW,
    Prod.snd_add, Prod.fst_add, toFullNoise₁_add, pscStor₁_add]; rfl

private lemma pscEncodeStor_add_stor₂ (hp : PSCParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (s₀ s₁ : PSCStateSpace hp F) (n : Fin hp.toRDCDSParams.N) (hn : ¬ n.1 < hp.toRDCDSParams.S)
    (i : Fin hp.P) (k : Fin hp.G₂) (col : Fin (hp.γ' k)) :
    (pscEncodeStor hp cn hB hL (s₀ + s₁).1 (s₀ + s₁).2.1 (s₀ + s₁).2.2 n).stor₂ hn i k col =
      (pscEncodeStor hp cn hB hL s₀.1 s₀.2.1 s₀.2.2 n).stor₂ hn i k col +
        (pscEncodeStor hp cn hB hL s₁.1 s₁.2.1 s₁.2.2 n).stor₂ hn i k col := by
  have hW : (s₀ + s₁).1 ∘ Fin.cast hL.symm =
      (s₀.1 ∘ Fin.cast hL.symm) + (s₁.1 ∘ Fin.cast hL.symm) := rfl
  rw [pscEncodeStor_stor₂, pscEncodeStor_stor₂, pscEncodeStor_stor₂, hW,
    Prod.snd_add, Prod.fst_add, Prod.snd_add, toFullNoise₁_add, toFullNoise₂_add, pscStor₂_add]
  rfl

private lemma pscStepNoise_case1_eq (hp : PSCParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r)
    (u : PSCUpdateRand hp F D X hDX) :
    let Z₁_sec : Case1SecNoise hp D X hCase1 F :=
      fun j ↦ Matrix.of (pscUpdateSecRawCase1Equiv hp F D X hDX hCase1 u.2 j)
    let noise := pscUpdateCase1Noise hp cn hB D X hCase1 (u.1 ∘ Fin.cast hL.symm) Z₁_sec
    pscStepNoise hp cn hB hL D X hDX u =
      (u.1, (ofFullNoise₁ hp noise.1, ofFullNoise₂ hp noise.2)) :=
  dite_eq_left hCase1

private lemma pscStepNoise_case2_eq (hp : PSCParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (hCase2 : ¬ D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r)
    (u : PSCUpdateRand hp F D X hDX) :
    let Z_raw := pscUpdateSecRawCase2Equiv hp F D X hDX hCase2 u.2
    let Z₁_sec : SecNoise₁ hp X F := fun j ↦ Matrix.of (Z_raw.1 j)
    let Z₂_sec : SecNoise₂ hp D X hDX F := fun i k ↦ Matrix.of (Z_raw.2 i k)
    let noise := pscUpdateCase2Noise hp cn hB D X hDX (u.1 ∘ Fin.cast hL.symm) Z₁_sec Z₂_sec
    pscStepNoise hp cn hB hL D X hDX u =
      (u.1, (ofFullNoise₁ hp noise.1, ofFullNoise₂ hp noise.2)) :=
  dite_eq_right hCase2

private lemma pscUpdate_indep (hp : PSCParams) {B : ℕ} {F : Type u} [Field F] [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ} {hDX : D.card + X ≤ hp.toRDCDSParams.omega}
    {S₀ : Ω → PSCStateSpace hp F} {U : Ω → PSCUpdateRand hp F D X hDX}
    (hS₀_meas : Measurable S₀) (hU_meas : Measurable U) (hindep : S₀ ⟂ᵢ[P] U)
    {Upload : Fin hp.toRDCDSParams.N → Type u} [∀ n, MeasurableSpace (Upload n)]
    (encodeUl : ∀ n, PSCUpdateRand hp F D X hDX → Upload n) :
    mutualInfoRV (fun ω ↦ ((U ω).1, fun n : ↥(Finset.univ \ D) ↦ encodeUl n.1 (U ω)))
      (fun ω n ↦ pscEncodeStor hp cn hB hL (S₀ ω).1 (S₀ ω).2.1 (S₀ ω).2.2 n) P = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  let gU : PSCUpdateRand hp F D X hDX →
      (Fin hp.toRDCDSParams.L → F) × (∀ n : ↥(Finset.univ \ D), Upload n.1) :=
    fun u_in ↦ (u_in.1, fun n ↦ encodeUl n.1 u_in)
  let gS : PSCStateSpace hp F → ∀ n : Fin hp.toRDCDSParams.N, PSCStorage hp F n :=
    fun s n ↦ pscEncodeStor hp cn hB hL s.1 s.2.1 s.2.2 n
  have hgU : Measurable gU := measurable_of_finite_singleton gU
  have hgS : Measurable gS := measurable_of_finite_singleton gS
  exact (mutualInfoRV_eq_zero_iff_indepFun
    (hgU.comp hU_meas).aemeasurable (hgS.comp hS₀_meas).aemeasurable).2
    (hindep.symm.comp hgU hgS)

private lemma pscUpdate_stor_trans (hp : PSCParams) {F : Type u} [Fintype F]
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : Fin hp.toRDCDSParams.N} {Ul : Type u} [Fintype Ul] [MeasurableSpace Ul]
    [MeasurableSingletonClass Ul] {s₀ s₁ : Ω → PSCStorage hp F n} {ul : Ω → Ul}
    (hs₀ : Measurable s₀) (hul : Measurable ul)
    (applyUl : PSCStorage hp F n × Ul → PSCStorage hp F n)
    (hcomp : s₁ = applyUl ∘ fun ω ↦ (s₀ ω, ul ω)) :
    condEntropyRVReal s₁ (fun ω ↦ (s₀ ω, ul ω)) P = 0 := by
  rw [hcomp]
  exact condEntropyRVReal_comp_self (measurable_of_finite_singleton applyUl)
    (hs₀.prodMk hul).aemeasurable

/-- Achievability of `UpdateStep` for `PSCParams`: given uniform state randomness `S₀` and
independent uniform update randomness `U` for `(D, X)` with `D.card + X ≤ p.omega`, the additive
state transition `S₁ = S₀ + pscStepNoise ∘ U` admits a valid `UpdateStep` with `u.drop = D`,
`u.X = X`, and `u.uploadCost = minUploadLP p D X`. -/
theorem pscUpdateStep_exists (hp : PSCParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (S₀ : Ω → PSCStateSpace hp F) (U : Ω → PSCUpdateRand hp F D X hDX)
    (hS₀_meas : Measurable S₀) (hU_meas : Measurable U)
    (hS₀_unif : P.map S₀ = (PMF.uniformFintype (PSCStateSpace hp F)).toMeasure)
    (hU_unif : P.map U = (PMF.uniformFintype (PSCUpdateRand hp F D X hDX)).toMeasure)
    (hindep : S₀ ⟂ᵢ[P] U) :
    let S₁ : Ω → PSCStateSpace hp F := fun ω ↦ S₀ ω + pscStepNoise hp cn hB hL D X hDX (U ω)
    let hS₁ := pscStepState_props hp cn hB hL P D X hDX S₀ U hS₀_meas hU_meas hS₀_unif hindep
    let st₀ := pscStorageState hp cn hB hL P (fun ω ↦ (S₀ ω).1) (fun ω ↦ (S₀ ω).2.1)
      (fun ω ↦ (S₀ ω).2.2) hS₀_meas hS₀_unif
    let st₁ := pscStorageState hp cn hB hL P (fun ω ↦ (S₁ ω).1) (fun ω ↦ (S₁ ω).2.1)
      (fun ω ↦ (S₁ ω).2.2) hS₁.1 hS₁.2
    ∃ (Upload : Fin hp.toRDCDSParams.N → Type u) (_ : ∀ n, Fintype (Upload n))
      (_ : ∀ n, MeasurableSpace (Upload n)) (_ : ∀ n, MeasurableSingletonClass (Upload n))
      (u : UpdateStep st₀ st₁ Upload),
      u.drop = D ∧ u.X = X ∧ u.uploadCost = minUploadLP hp.toRDCDSParams D X := by
  intro S₁ hS₁ st₀ st₁
  let p := hp.toRDCDSParams
  have hL_pos : (0 : ℝ) < p.L := by exact_mod_cast p.L_pos
  have hKc_pos : (0 : ℝ) < p.K_c := by exact_mod_cast p.Kc_pos
  have hX_lt : X < p.R_r :=
    lt_of_le_of_lt ((Nat.le_add_left X D.card).trans hDX) hp.toRDCDSParams.omega_lt_Rr
  have hD_le_N : D.card ≤ p.N := by
    have := hp.toRDCDSParams.omega_lt_N; dsimp only [p] at *; omega
  have hAvail_card : (Finset.univ \ D).card = p.N - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
  have hU_fst_meas : Measurable (fun ω ↦ (U ω).1) := measurable_fst.comp hU_meas
  have hU_snd_meas : Measurable (fun ω ↦ (U ω).2) := measurable_snd.comp hU_meas
  have hU_split := indepFun_of_map_prod_eq_uniformFintype
    hU_fst_meas.aemeasurable hU_snd_meas.aemeasurable hU_unif
  have hmap_UZ : P.map (fun ω ↦ ((U ω).1, (U ω).2)) =
      (P.map (fun ω ↦ (U ω).1)).prod
        (PMF.uniformFintype (PSCUpdateSecRaw hp F D X hDX)).toMeasure := by
    rw [hU_split.1, hU_unif, uniformFintype_toMeasure_prod]
  by_cases hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r
  · let J₁ := pscCase1G₁ hp D X
    have hJ₁ : J₁ ≤ hp.G₁ := pscCase1G₁_le hp hCase1
    let Upload : Fin hp.toRDCDSParams.N → Type u :=
      fun _ ↦ ∀ j : Fin J₁, Fin (hp.γ ⟨j.1, j.2.trans_le hJ₁⟩) → F
    let _ : ∀ n, Fintype (Upload n) := fun _ ↦ Pi.instFintype
    let _ : ∀ n, MeasurableSpace (Upload n) := fun _ ↦ MeasurableSpace.pi
    let _ : ∀ n, MeasurableSingletonClass (Upload n) := fun _ ↦ inferInstance
    let toZ₁ : PSCUpdateSecRaw hp F D X hDX → Case1SecNoise hp D X hCase1 F :=
      fun z j ↦ Matrix.of (pscUpdateSecRawCase1Equiv hp F D X hDX hCase1 z j)
    let toZ₁_equiv : PSCUpdateSecRaw hp F D X hDX ≃ Case1SecNoise hp D X hCase1 F :=
      (pscUpdateSecRawCase1Equiv hp F D X hDX hCase1).trans
        (Equiv.piCongrRight fun _ ↦ Matrix.of)
    let encodeUl : ∀ n : Fin hp.toRDCDSParams.N, PSCUpdateRand hp F D X hDX → Upload n :=
      fun n u_in j col ↦
        pscStor₁ hp cn hB (u_in.1 ∘ Fin.cast hL.symm)
          (pscUpdateCase1Noise hp cn hB D X hCase1 (u_in.1 ∘ Fin.cast hL.symm) (toZ₁ u_in.2)).1
          n ⟨j.1, j.2.trans_le hJ₁⟩ col
    let applyUl : ∀ n : Fin hp.toRDCDSParams.N, PSCStorage hp F n × Upload n → PSCStorage hp F n :=
      fun _ p_in ↦
        { stor₁ := fun j col ↦
            p_in.1.stor₁ j col + if hj : j.1 < J₁ then p_in.2 ⟨j.1, hj⟩ col else 0
          stor₂ := p_in.1.stor₂ }
    have hstep_stor₁ : ∀ ω n j col,
        (st₁.stor n ω).stor₁ j col = (st₀.stor n ω).stor₁ j col +
          pscStor₁ hp cn hB ((U ω).1 ∘ Fin.cast hL.symm)
            (pscUpdateCase1Noise hp cn hB D X hCase1
              ((U ω).1 ∘ Fin.cast hL.symm) (toZ₁ (U ω).2)).1 n j col := fun ω n j col ↦ by
      change (pscEncodeStor hp cn hB hL (S₁ ω).1 (S₁ ω).2.1 (S₁ ω).2.2 n).stor₁ j col = _
      rw [pscEncodeStor_add_stor₁, pscStepNoise_case1_eq hp cn hB hL D X hDX hCase1 (U ω)]
      congr 1
    have hstep_stor₂ : ∀ ω n (hn : ¬ n.1 < hp.toRDCDSParams.S),
        (st₁.stor n ω).stor₂ hn = (st₀.stor n ω).stor₂ hn := fun ω n hn ↦ by
      funext i k col
      change (pscEncodeStor hp cn hB hL (S₁ ω).1 (S₁ ω).2.1 (S₁ ω).2.2 n).stor₂ hn i k col = _
      rw [pscEncodeStor_add_stor₂, pscStepNoise_case1_eq hp cn hB hL D X hDX hCase1 (U ω)]
      change (st₀.stor n ω).stor₂ hn i k col + _ = _
      rw [pscEncodeStor_stor₂, toFullNoise₁_ofFullNoise₁, toFullNoise₂_ofFullNoise₂, pscStor₂_def]
      dsimp only
      have h0 := congrFun (pscGen₂_pscUpdateCase1Noise_drop_zero hp cn hB D X hCase1
        ((U ω).1 ∘ Fin.cast hL.symm) (toZ₁ (U ω).2) i k n) col
      rw [h0, Pi.zero_apply, add_zero]
    let u : UpdateStep st₀ st₁ Upload :=
      { drop := D
        X := X
        X_lt := hX_lt
        incr := fun ω ↦ (U ω).1
        measurable_incr := hU_fst_meas
        unif_incr := hU_split.1
        ul := fun n ω ↦ encodeUl n (U ω)
        measurable_ul := fun n ↦ (measurable_of_finite_singleton (encodeUl n)).comp hU_meas
        correct := fun ω ↦ by
          change (S₀ ω + pscStepNoise hp cn hB hL D X hDX (U ω)).1 = _
          rw [Prod.fst_add, pscStepNoise_fst]; rfl
        xSecure := fun 𝒳 hdisj h𝒳 ↦ by
          let Obs := ∀ j : Fin J₁, Matrix (Fin X) (Fin (hp.γ ⟨j.1, j.2.trans_le hJ₁⟩)) F
          let _ : MeasurableSpace Obs := ⊤
          let _ : MeasurableSingletonClass Obs := ⟨fun _ ↦ trivial⟩
          let φ : (Fin hp.toRDCDSParams.L → F) → PSCUpdateSecRaw hp F D X hDX → Obs :=
            fun Δ z j ↦ (pscC₁ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id *
              pscGen₁ hp (Δ ∘ Fin.cast hL.symm)
                (pscUpdateCase1Noise hp cn hB D X hCase1 (Δ ∘ Fin.cast hL.symm) (toZ₁ z)).1
                ⟨j.1, j.2.trans_le hJ₁⟩
          have hφ_bij : ∀ Δ, Function.Bijective (φ Δ) := fun Δ ↦
            (pscGen₁_pscUpdateCase1Noise_sec_bijective hp cn hB D X hCase1 𝒳 hdisj h𝒳
              (Δ ∘ Fin.cast hL.symm)).comp toZ₁_equiv.bijective
          obtain ⟨_, _, hI⟩ := indepFun_of_bij_uniform hU_fst_meas.aemeasurable
            hU_snd_meas.aemeasurable hmap_UZ hφ_bij
            (measurable_of_finite_singleton (fun q : PSCUpdateRand hp F D X hDX ↦ φ q.1 q.2))
          let extract : Obs → (∀ n : 𝒳, Upload n.1) := fun obs n j col ↦
            obs j ((𝒳.orderIsoOfFin h𝒳).symm n) col
          have hextract_eq : (fun ω (n : 𝒳) ↦ encodeUl n.1 (U ω)) =
              fun ω ↦ extract (φ (U ω).1 (U ω).2) := by
            funext ω n j col
            have hidx : 𝒳.orderEmbOfFin h𝒳 ((𝒳.orderIsoOfFin h𝒳).symm n) = n.1 :=
              congrArg Subtype.val ((𝒳.orderIsoOfFin h𝒳).apply_symm_apply n)
            dsimp only [encodeUl, extract, φ]
            rw [pscStor₁_def]; dsimp only; rw [Matrix.mul_apply, Matrix.mul_apply]
            simp only [Matrix.submatrix_apply, id_eq, hidx]
          rw [hextract_eq]
          exact mutualInfoRV_comp_right_eq_zero hU_fst_meas.aemeasurable
            ((measurable_of_finite_singleton
              (fun q : PSCUpdateRand hp F D X hDX ↦ φ q.1 q.2)).comp hU_meas).aemeasurable
            (measurable_of_finite_singleton extract) hI
        stor_trans := fun n _ ↦ pscUpdate_stor_trans hp P (st₀.measurable_stor n)
          ((measurable_of_finite_singleton (encodeUl n)).comp hU_meas) (applyUl n) <| by
            funext ω; refine PSCStorage.ext ?_ ?_
            · funext j col; rw [hstep_stor₁]; dsimp only [Function.comp_apply, applyUl]
              by_cases hj : j.1 < J₁
              · rw [dite_eq_left hj]
              · rw [dite_eq_right hj, pscStor₁_def]; dsimp only
                have h0 := pscGen₁_pscUpdateCase1Noise_zero_of_ge hp cn hB D X hCase1
                  ((U ω).1 ∘ Fin.cast hL.symm) (toZ₁ (U ω).2) j (not_lt.1 hj)
                rw [h0, Matrix.mul_zero]; rfl
            · funext hn; exact hstep_stor₂ ω n hn
        stor_drop := fun n hn ↦ by
          funext ω; refine PSCStorage.ext ?_ ?_
          · funext j col; rw [hstep_stor₁, pscStor₁_def]; dsimp only
            have h0 := congrFun (pscGen₁_pscUpdateCase1Noise_drop_zero hp cn hB D X hCase1
              ((U ω).1 ∘ Fin.cast hL.symm) (toZ₁ (U ω).2) j hn) col
            change (st₀.stor n ω).stor₁ j col + _ = _; rw [h0, Pi.zero_apply, add_zero]
          · funext hnS; exact hstep_stor₂ ω n hnS
        indep := pscUpdate_indep hp cn hB hL P hS₀_meas hU_meas hindep encodeUl }
    refine ⟨Upload, inferInstance, inferInstance, inferInstance, u, rfl, rfl,
      le_antisymm ?_ (uploadCost_ge_minUploadLP u)⟩
    rw [UpdateStep.uploadCost_def, minUploadLP_eq_case1_of_lt hp.hSKc hp.hSRr hCase1]
    have hKc := hp.toRDCDSParams.Kc_pos
    let den : ℕ := hp.toRDCDSParams.R_r - D.card - X
    have hden_pos : 0 < den := by dsimp only [den]; omega
    have hden_real : (den : ℝ) = (p.R_r : ℝ) - D.card - X := by
      have h1 : D.card ≤ hp.toRDCDSParams.R_r := by omega
      have h2 : X ≤ hp.toRDCDSParams.R_r - D.card := by omega
      dsimp only [den, p]; rw [Nat.cast_sub h2, Nat.cast_sub h1]
    have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    let k : ℕ := hp.canonicalL / den
    have hk_eq : ∑ j : Fin J₁, hp.γ ⟨j.1, j.2.trans_le hJ₁⟩ = k := pscCase1_sum_γ hp hCase1
    have hdvd : den ∣ hp.canonicalL := pscCase1_dvd_canonicalL hp hCase1
    have hk_real : (k : ℝ) = (p.L : ℝ) / (den : ℝ) := by
      have hmul_r : (den : ℝ) * (k : ℝ) = (p.L : ℝ) := by
        rw [hL]; exact_mod_cast Nat.mul_div_cancel' hdvd
      exact eq_div_of_mul_eq hden_ne (by linarith)
    have hsum_le : ∑ n ∈ Finset.univ \ D,
        shannonEntropyRVReal (u.ul n) P / Real.log (Fintype.card F) ≤
        ((p.N : ℝ) - D.card) * ((p.L : ℝ) / (den : ℝ)) := by
      calc ∑ n ∈ Finset.univ \ D,
            shannonEntropyRVReal (u.ul n) P / Real.log (Fintype.card F)
          ≤ ∑ _n ∈ Finset.univ \ D, (k : ℝ) := Finset.sum_le_sum fun n _ ↦ by
            have hcard : Fintype.card (Upload n) = (Fintype.card F) ^ k := by
              rw [card_pi_fin_fun, hk_eq]
            exact qaryEntropyRV_le_nat_of_card_eq_pow (u.ul n) P hcard
        _ = ((Finset.univ \ D).card : ℝ) * (k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((p.N : ℝ) - D.card) * ((p.L : ℝ) / (den : ℝ)) := by
            rw [hAvail_card, Nat.cast_sub hD_le_N, hk_real]
    calc (∑ n ∈ Finset.univ \ D,
            shannonEntropyRVReal (u.ul n) P / Real.log (Fintype.card F)) / (p.L : ℝ)
        ≤ (((p.N : ℝ) - D.card) * ((p.L : ℝ) / (den : ℝ))) / (p.L : ℝ) :=
            div_le_div_of_nonneg_right hsum_le hL_pos.le
      _ = ((p.N : ℝ) - D.card) / ((p.R_r : ℝ) - D.card - X) := by
            rw [← hden_real]; field_simp
  · have hCase2_gt : p.R_r < D.card + X + p.K_c := lt_of_not_ge hCase1
    let Upload : Fin hp.toRDCDSParams.N → Type u := PSCUpdateCase2Ul hp F D X hDX
    let toZ : PSCUpdateSecRaw hp F D X hDX → SecNoise₁ hp X F × SecNoise₂ hp D X hDX F :=
      fun z ↦
        let z' := pscUpdateSecRawCase2Equiv hp F D X hDX hCase1 z
        (fun j ↦ Matrix.of (z'.1 j), fun i k ↦ Matrix.of (z'.2 i k))
    let toZ_equiv : PSCUpdateSecRaw hp F D X hDX ≃ SecNoise₁ hp X F × SecNoise₂ hp D X hDX F :=
      (pscUpdateSecRawCase2Equiv hp F D X hDX hCase1).trans
        ((Equiv.piCongrRight fun _ ↦ Matrix.of).prodCongr
          (Equiv.piCongrRight fun _ ↦ Equiv.piCongrRight fun _ ↦ Matrix.of))
    let encodeUl : ∀ n : Fin hp.toRDCDSParams.N, PSCUpdateRand hp F D X hDX → Upload n :=
      fun n u_in ↦
        let noise := pscUpdateCase2Noise hp cn hB D X hDX
          (u_in.1 ∘ Fin.cast hL.symm) (toZ u_in.2).1 (toZ u_in.2).2
        { ul₁ := pscStor₁ hp cn hB (u_in.1 ∘ Fin.cast hL.symm) noise.1 n
          ul₂ := fun _ i k col ↦
            pscStor₂ hp cn hB (u_in.1 ∘ Fin.cast hL.symm) noise.1 noise.2 n
              ⟨i.1, i.2.trans_le (pscCase2P_le hp hDX)⟩
              ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩ col }
    let applyUl : ∀ n : Fin hp.toRDCDSParams.N, PSCStorage hp F n × Upload n → PSCStorage hp F n :=
      fun _ p_in ↦
        { stor₁ := fun j col ↦ p_in.1.stor₁ j col + p_in.2.ul₁ j col
          stor₂ := fun hn i k col ↦
            p_in.1.stor₂ hn i k col +
              if hik : i.1 < pscCase2P hp D X ∧ k.1 < pscCase2G₂ hp D X then
                p_in.2.ul₂ hn ⟨i.1, hik.1⟩ ⟨k.1, hik.2⟩ col
              else 0 }
    have hstep_stor₁ : ∀ ω n j col,
        (st₁.stor n ω).stor₁ j col = (st₀.stor n ω).stor₁ j col +
          pscStor₁ hp cn hB ((U ω).1 ∘ Fin.cast hL.symm)
            (pscUpdateCase2Noise hp cn hB D X hDX ((U ω).1 ∘ Fin.cast hL.symm)
              (toZ (U ω).2).1 (toZ (U ω).2).2).1 n j col := fun ω n j col ↦ by
      change (pscEncodeStor hp cn hB hL (S₁ ω).1 (S₁ ω).2.1 (S₁ ω).2.2 n).stor₁ j col = _
      rw [pscEncodeStor_add_stor₁, pscStepNoise_case2_eq hp cn hB hL D X hDX hCase1 (U ω)]
      congr 1
    have hstep_stor₂ : ∀ ω n (hn : ¬ n.1 < hp.toRDCDSParams.S) i k col,
        (st₁.stor n ω).stor₂ hn i k col = (st₀.stor n ω).stor₂ hn i k col +
          pscStor₂ hp cn hB ((U ω).1 ∘ Fin.cast hL.symm)
            (pscUpdateCase2Noise hp cn hB D X hDX ((U ω).1 ∘ Fin.cast hL.symm)
              (toZ (U ω).2).1 (toZ (U ω).2).2).1
            (pscUpdateCase2Noise hp cn hB D X hDX ((U ω).1 ∘ Fin.cast hL.symm)
              (toZ (U ω).2).1 (toZ (U ω).2).2).2 n i k col := fun ω n hn i k col ↦ by
      change (pscEncodeStor hp cn hB hL (S₁ ω).1 (S₁ ω).2.1 (S₁ ω).2.2 n).stor₂ hn i k col = _
      rw [pscEncodeStor_add_stor₂, pscStepNoise_case2_eq hp cn hB hL D X hDX hCase1 (U ω)]
      congr 1
    let u : UpdateStep st₀ st₁ Upload :=
      { drop := D
        X := X
        X_lt := hX_lt
        incr := fun ω ↦ (U ω).1
        measurable_incr := hU_fst_meas
        unif_incr := hU_split.1
        ul := fun n ω ↦ encodeUl n (U ω)
        measurable_ul := fun n ↦ (measurable_of_finite_singleton (encodeUl n)).comp hU_meas
        correct := fun ω ↦ by
          change (S₀ ω + pscStepNoise hp cn hB hL D X hDX (U ω)).1 = _
          rw [Prod.fst_add, pscStepNoise_fst]; rfl
        xSecure := fun 𝒳 hdisj h𝒳 ↦ by
          obtain ⟨𝒳₁_pad, h𝒳₁_sub, hdisj₁, _, h𝒳₁_card⟩ :=
            exists_uncon_sec_superset hp.toRDCDSParams hp.hSKc D X hDX 𝒳 hdisj h𝒳
          let Obs := SecNoise₁ hp X F × SecNoise₂ hp D X hDX F
          let _ : MeasurableSpace Obs := ⊤
          let _ : MeasurableSingletonClass Obs := ⟨fun _ ↦ trivial⟩
          let φ : (Fin hp.toRDCDSParams.L → F) → PSCUpdateSecRaw hp F D X hDX → Obs :=
            fun Δ z ↦
              let noise := pscUpdateCase2Noise hp cn hB D X hDX
                (Δ ∘ Fin.cast hL.symm) (toZ z).1 (toZ z).2
              ((fun j ↦ (pscC₁ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id *
                  pscGen₁ hp (Δ ∘ Fin.cast hL.symm) noise.1 j),
               (fun i k ↦ (pscC₂ hp cn hB).submatrix (𝒳₁_pad.orderEmbOfFin h𝒳₁_card) id *
                  pscGen₂ hp (Δ ∘ Fin.cast hL.symm) noise.1 noise.2
                    ⟨i.1, i.2.trans_le (pscCase2P_le hp hDX)⟩
                    ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩))
          have hφ_bij : ∀ Δ, Function.Bijective (φ Δ) := fun Δ ↦
            (pscGen_pscUpdateCase2Noise_sec_bijective hp cn hB D X hDX 𝒳 hdisj h𝒳
              𝒳₁_pad hdisj₁ h𝒳₁_card (Δ ∘ Fin.cast hL.symm)).comp toZ_equiv.bijective
          obtain ⟨_, _, hI⟩ := indepFun_of_bij_uniform hU_fst_meas.aemeasurable
            hU_snd_meas.aemeasurable hmap_UZ hφ_bij
            (measurable_of_finite_singleton (fun q : PSCUpdateRand hp F D X hDX ↦ φ q.1 q.2))
          let extract : Obs → (∀ n : 𝒳, Upload n.1) := fun obs n ↦
            { ul₁ := fun j col ↦ obs.1 j ((𝒳.orderIsoOfFin h𝒳).symm n) col
              ul₂ := fun hnS i k col ↦
                have hn_pad : n.1 ∈ 𝒳₁_pad :=
                  h𝒳₁_sub (Finset.mem_filter.2 ⟨n.2, not_lt.1 hnS⟩)
                obs.2 i k ((𝒳₁_pad.orderIsoOfFin h𝒳₁_card).symm ⟨n.1, hn_pad⟩) col }
          have hextract_eq : (fun ω (n : 𝒳) ↦ encodeUl n.1 (U ω)) =
              fun ω ↦ extract (φ (U ω).1 (U ω).2) := by
            funext ω n
            have hidx : 𝒳.orderEmbOfFin h𝒳 ((𝒳.orderIsoOfFin h𝒳).symm n) = n.1 :=
              congrArg Subtype.val ((𝒳.orderIsoOfFin h𝒳).apply_symm_apply n)
            refine PSCUpdateCase2Ul.ext ?_ ?_
            · funext j col; dsimp only [encodeUl, extract, φ]
              rw [pscStor₁_def]; dsimp only; rw [Matrix.mul_apply, Matrix.mul_apply]
              simp only [Matrix.submatrix_apply, id_eq, hidx]
            · funext hnS i k col
              have hn_pad : n.1 ∈ 𝒳₁_pad :=
                h𝒳₁_sub (Finset.mem_filter.2 ⟨n.2, not_lt.1 hnS⟩)
              have hidx₁ : 𝒳₁_pad.orderEmbOfFin h𝒳₁_card
                  ((𝒳₁_pad.orderIsoOfFin h𝒳₁_card).symm ⟨n.1, hn_pad⟩) = n.1 :=
                congrArg Subtype.val
                  ((𝒳₁_pad.orderIsoOfFin h𝒳₁_card).apply_symm_apply ⟨n.1, hn_pad⟩)
              dsimp only [encodeUl, extract, φ]
              rw [pscStor₂_def]; dsimp only; rw [Matrix.mul_apply, Matrix.mul_apply]
              simp only [Matrix.submatrix_apply, id_eq, hidx₁]
          rw [hextract_eq]
          exact mutualInfoRV_comp_right_eq_zero hU_fst_meas.aemeasurable
            ((measurable_of_finite_singleton
              (fun q : PSCUpdateRand hp F D X hDX ↦ φ q.1 q.2)).comp hU_meas).aemeasurable
            (measurable_of_finite_singleton extract) hI
        stor_trans := fun n _ ↦ pscUpdate_stor_trans hp P (st₀.measurable_stor n)
          ((measurable_of_finite_singleton (encodeUl n)).comp hU_meas) (applyUl n) <| by
            funext ω; refine PSCStorage.ext ?_ ?_
            · funext j col; rw [hstep_stor₁]; rfl
            · funext hn i k col; rw [hstep_stor₂]; dsimp only [Function.comp_apply, applyUl]
              by_cases hik : i.1 < pscCase2P hp D X ∧ k.1 < pscCase2G₂ hp D X
              · rw [dite_eq_left hik]
              · rw [dite_eq_right hik, pscStor₂_def]; dsimp only
                have hge : pscCase2P hp D X ≤ i.1 ∨ pscCase2G₂ hp D X ≤ k.1 := by omega
                have h0 := pscGen₂_pscUpdateCase2Noise_zero_of_ge hp cn hB D X hDX
                  ((U ω).1 ∘ Fin.cast hL.symm) (toZ (U ω).2).1 (toZ (U ω).2).2 i k hge
                rw [h0, Matrix.mul_zero]; rfl
        stor_drop := fun n hn ↦ by
          funext ω; refine PSCStorage.ext ?_ ?_
          · funext j col; rw [hstep_stor₁, pscStor₁_def]; dsimp only
            have h0 := congrFun (pscGen₁_pscUpdateCase2Noise_drop_zero hp cn hB D X hDX
              ((U ω).1 ∘ Fin.cast hL.symm) (toZ (U ω).2).1 (toZ (U ω).2).2 j hn) col
            change (st₀.stor n ω).stor₁ j col + _ = _; rw [h0, Pi.zero_apply, add_zero]
          · funext hnS i k col; rw [hstep_stor₂, pscStor₂_def]; dsimp only
            have hnD₁ : n ∈ D.filter (fun m : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ m.1) :=
              Finset.mem_filter.2 ⟨hn, not_lt.1 hnS⟩
            have h0 := congrFun (pscGen₂_pscUpdateCase2Noise_drop_zero hp cn hB D X hDX
              ((U ω).1 ∘ Fin.cast hL.symm) (toZ (U ω).2).1 (toZ (U ω).2).2 i k hnD₁) col
            change (st₀.stor n ω).stor₂ hnS i k col + _ = _; rw [h0, Pi.zero_apply, add_zero]
        indep := pscUpdate_indep hp cn hB hL P hS₀_meas hU_meas hindep encodeUl }
    refine ⟨Upload, inferInstance, inferInstance, inferInstance, u, rfl, rfl,
      le_antisymm ?_ (uploadCost_ge_minUploadLP u)⟩
    rw [UpdateStep.uploadCost_def, minUploadLP_eq_case2_of_lt hp.hSKc hp.hSRr hCase2_gt hDX]
    let D₁ := D.filter (fun n : Fin p.N ↦ p.S ≤ n.1)
    let D₂ := D.filter (fun n : Fin p.N ↦ n.1 < p.S)
    let A := (Finset.univ \ D).filter (fun n : Fin p.N ↦ p.S ≤ n.1)
    let B_set := (Finset.univ \ D).filter (fun n : Fin p.N ↦ n.1 < p.S)
    obtain ⟨hdisjAB, hunionAB, hA_card, hB_card, hD₁_le, hD₂_le, hD_add⟩ := avail_split_cards p D
    have hω := hp.omega_eq; have hSRr := hp.hSRr
    have hD₁_le_D : D₁.card ≤ D.card := Finset.card_filter_le _ _
    let den : ℕ := p.R_r - p.S - D₁.card - X
    have hden_pos : 0 < den := by dsimp only [den, p] at *; omega
    have hden_real : (den : ℝ) = (p.R_r : ℝ) - p.S - D₁.card - X := by
      have h1 : p.S ≤ p.R_r := hSRr.le
      have h2 : D₁.card ≤ p.R_r - p.S := by dsimp only [p] at *; omega
      have h3 : X ≤ p.R_r - p.S - D₁.card := by dsimp only [p] at *; omega
      dsimp only [den]; rw [Nat.cast_sub h3, Nat.cast_sub h2, Nat.cast_sub h1]
    have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    let m : ℕ := hp.L' / den
    have hm_eq : ∑ k : Fin (pscCase2G₂ hp D X),
        hp.γ' ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩ = m := pscCase2_sum_γ' hp hDX
    have hdvd : den ∣ hp.L' := pscCase2_dvd_L' hp hDX
    have hL'_real : (hp.L' : ℝ) = (p.L : ℝ) / (p.K_c : ℝ) := by
      have hmul : (p.K_c : ℝ) * (hp.L' : ℝ) = (p.L : ℝ) := by
        rw [hL, ← hp.Kc_mul_L']; push_cast; rfl
      exact eq_div_of_mul_eq hKc_pos.ne' (by linarith)
    have hm_real : (m : ℝ) = (p.L : ℝ) / ((p.K_c : ℝ) * (den : ℝ)) := by
      have hmul_r : (den : ℝ) * (m : ℝ) = (hp.L' : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      rw [eq_div_of_mul_eq hden_ne (by linarith : (m : ℝ) * (den : ℝ) = (hp.L' : ℝ)), hL'_real]
      ring
    have hsumB : ∑ n ∈ B_set,
        shannonEntropyRVReal (u.ul n) P / Real.log (Fintype.card F) ≤
        ((p.S : ℝ) - D₂.card) * ((p.L : ℝ) / (p.K_c : ℝ)) := by
      calc ∑ n ∈ B_set,
            shannonEntropyRVReal (u.ul n) P / Real.log (Fintype.card F)
          ≤ ∑ _n ∈ B_set, (hp.L' : ℝ) := Finset.sum_le_sum fun n hn ↦ by
            have hnS : n.1 < p.S := (Finset.mem_filter.1 hn).2
            have heq : Upload n ≃ PSCPrimaryVec hp F :=
              { toFun := PSCUpdateCase2Ul.ul₁
                invFun := fun v ↦ ⟨v, fun h ↦ absurd hnS h⟩
                left_inv := fun d ↦ by ext <;> [rfl; exact absurd hnS ‹_›]
                right_inv := fun _ ↦ rfl }
            have hcard : Fintype.card (Upload n) = (Fintype.card F) ^ hp.L' := by
              rw [Fintype.card_congr heq, card_PSCPrimaryVec]
            exact qaryEntropyRV_le_nat_of_card_eq_pow (u.ul n) P hcard
        _ = (B_set.card : ℝ) * (hp.L' : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((p.S : ℝ) - D₂.card) * ((p.L : ℝ) / (p.K_c : ℝ)) := by
            rw [hB_card, Nat.cast_sub hD₂_le, hL'_real]
    have hsumA : ∑ n ∈ A,
        shannonEntropyRVReal (u.ul n) P / Real.log (Fintype.card F) ≤
        ((p.N : ℝ) - p.S - D₁.card) * ((hp.L' : ℝ) + (pscCase2P hp D X : ℝ) * (m : ℝ)) := by
      calc ∑ n ∈ A,
            shannonEntropyRVReal (u.ul n) P / Real.log (Fintype.card F)
          ≤ ∑ _n ∈ A, ((hp.L' : ℝ) + (pscCase2P hp D X : ℝ) * (m : ℝ)) :=
            Finset.sum_le_sum fun n hn ↦ by
              have hnS : ¬ n.1 < p.S := not_lt.2 (Finset.mem_filter.1 hn).2
              have heq : Upload n ≃ PSCPrimaryVec hp F ×
                  (Fin (pscCase2P hp D X) → ∀ k : Fin (pscCase2G₂ hp D X),
                    Fin (hp.γ' ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩) → F) :=
                { toFun := fun d ↦ (d.ul₁, d.ul₂ hnS)
                  invFun := fun p_ul ↦ ⟨p_ul.1, fun _ ↦ p_ul.2⟩
                  left_inv := fun d ↦ by ext <;> rfl
                  right_inv := fun _ ↦ rfl }
              have hcard : Fintype.card (Upload n) =
                  (Fintype.card F) ^ (hp.L' + pscCase2P hp D X * m) := by
                rw [Fintype.card_congr heq, Fintype.card_prod, card_PSCPrimaryVec,
                  Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  card_pi_fin_fun, hm_eq, ← pow_mul, ← pow_add, mul_comm]
              have hle := qaryEntropyRV_le_nat_of_card_eq_pow (u.ul n) P hcard
              push_cast at hle; exact hle
        _ = (A.card : ℝ) * ((hp.L' : ℝ) + (pscCase2P hp D X : ℝ) * (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((p.N : ℝ) - p.S - D₁.card) * ((hp.L' : ℝ) + (pscCase2P hp D X : ℝ) * (m : ℝ)) := by
            rw [hA_card, Nat.cast_sub hD₁_le, Nat.cast_sub p.hS_le]
    have hP_real : (pscCase2P hp D X : ℝ) = (D.card : ℝ) + X + p.K_c - p.R_r := by
      rw [pscCase2P_def, Nat.cast_sub hCase2_gt.le]; push_cast; rfl
    have hD_real : (D.card : ℝ) = (D₁.card : ℝ) + D₂.card := by exact_mod_cast hD_add.symm
    have htot : ∑ n ∈ Finset.univ \ D,
        shannonEntropyRVReal (u.ul n) P / Real.log (Fintype.card F) ≤
        ((p.N : ℝ) - p.S - D₁.card) * ((hp.L' : ℝ) + (pscCase2P hp D X : ℝ) * (m : ℝ)) +
          ((p.S : ℝ) - D₂.card) * ((p.L : ℝ) / (p.K_c : ℝ)) := by
      rw [← hunionAB, Finset.sum_union hdisjAB]; linarith
    calc (∑ n ∈ Finset.univ \ D,
            shannonEntropyRVReal (u.ul n) P / Real.log (Fintype.card F)) / (p.L : ℝ)
        ≤ (((p.N : ℝ) - p.S - D₁.card) * ((hp.L' : ℝ) + (pscCase2P hp D X : ℝ) * (m : ℝ)) +
            ((p.S : ℝ) - D₂.card) * ((p.L : ℝ) / (p.K_c : ℝ))) / (p.L : ℝ) :=
            div_le_div_of_nonneg_right htot hL_pos.le
      _ = ((p.N : ℝ) - p.S - D₁.card) / ((p.R_r : ℝ) - p.S - D₁.card - X) -
            ((p.S : ℝ) - D₂.card) * ((p.N : ℝ) - p.R_r + X) /
              ((p.K_c : ℝ) * ((p.R_r : ℝ) - p.S - D₁.card - X)) := by
            rw [hL'_real, hm_real, hP_real, hD_real, ← hden_real]
            have hL_ne : (p.L : ℝ) ≠ 0 := hL_pos.ne'
            have hKc_ne : (p.K_c : ℝ) ≠ 0 := hKc_pos.ne'
            field_simp; rw [hden_real]; ring

/-- Update-threshold achievability for `PSCParams`: for any `X ≤ p.omega`, the threshold
`R_u = N - omega + X` is operationally achievable over any finite field `F` with
`N + hp.spec₁.R_rows ≤ Fintype.card F`. -/
theorem psc_hasUpdateThreshold (hp : PSCParams) {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (hcard : hp.toRDCDSParams.N + hp.spec₁.R_rows ≤ Fintype.card F)
    {X : ℕ} (hX : X ≤ hp.toRDCDSParams.omega) :
    HasUpdateThreshold hp.toRDCDSParams F X (hp.toRDCDSParams.N - hp.toRDCDSParams.omega + X) := by
  rw [hasUpdateThreshold_def]
  have hω_lt_N := hp.toRDCDSParams.omega_lt_N
  refine ⟨lt_of_le_of_lt hX hp.toRDCDSParams.omega_lt_Rr, by omega, fun D hD ↦ ?_⟩
  have hD_le : D.card ≤ hp.toRDCDSParams.N := by simpa using Finset.card_le_univ D
  have hDX : D.card + X ≤ hp.toRDCDSParams.omega := by omega
  obtain ⟨cn⟩ := CauchyNodes.exists_of_card_le (F := F) hcard
  let Ω := PSCStateSpace hp F × PSCUpdateRand hp F D X hDX
  let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  have hmap_id : P.map (fun ω : Ω ↦ (ω.1, ω.2)) = (PMF.uniformFintype Ω).toMeasure := by
    change P.map id = _; exact Measure.map_id
  obtain ⟨hS₀_unif, hU_unif, hindep⟩ := indepFun_of_map_prod_eq_uniformFintype
    (measurable_fst (α := PSCStateSpace hp F) (β := PSCUpdateRand hp F D X hDX)).aemeasurable
    (measurable_snd (α := PSCStateSpace hp F) (β := PSCUpdateRand hp F D X hDX)).aemeasurable
    hmap_id
  obtain ⟨Upload, instF, instM, instS, u, hdrop, hXeq, _⟩ :=
    pscUpdateStep_exists hp cn le_rfl hL P D X hDX Prod.fst Prod.snd
      measurable_fst measurable_snd hS₀_unif hU_unif hindep
  exact ⟨Ω, inferInstance, P, inferInstance, PSCStorage hp F, inferInstance, inferInstance,
    inferInstance, _, _, Upload, instF, instM, instS, u, hdrop, hXeq⟩

end SingleStepUpdate

/-! ### 3. Infinite-Horizon Operational Trajectory Achievability -/

section Trajectory

private def pscOpCoord (hp : PSCParams) (F : Type u) : OpSpec hp.toRDCDSParams → Type u
  | .read _ _ => PUnit.{u + 1}
  | .update D X hDX => PSCUpdateRand hp F D X hDX

private instance instFintypePscOpCoord (hp : PSCParams) (F : Type u) [Fintype F] :
    (op : OpSpec hp.toRDCDSParams) → Fintype (pscOpCoord hp F op)
  | .read _ _ => inferInstanceAs (Fintype PUnit.{u + 1})
  | .update D X hDX => inferInstanceAs (Fintype (PSCUpdateRand hp F D X hDX))

private instance instNonemptyPscOpCoord (hp : PSCParams) (F : Type u) [Nonempty F] :
    (op : OpSpec hp.toRDCDSParams) → Nonempty (pscOpCoord hp F op)
  | .read _ _ => ⟨PUnit.unit⟩
  | .update D X hDX => inferInstanceAs (Nonempty (PSCUpdateRand hp F D X hDX))

private instance instMeasurableSpacePscOpCoord (hp : PSCParams) (F : Type u) [MeasurableSpace F] :
    (op : OpSpec hp.toRDCDSParams) → MeasurableSpace (pscOpCoord hp F op)
  | .read _ _ => ⊤
  | .update D X hDX => inferInstanceAs (MeasurableSpace (PSCUpdateRand hp F D X hDX))

private instance instMeasurableSingletonClassPscOpCoord (hp : PSCParams) (F : Type u)
    [MeasurableSpace F] [MeasurableSingletonClass F] :
    (op : OpSpec hp.toRDCDSParams) → MeasurableSingletonClass (pscOpCoord hp F op)
  | .read _ _ => ⟨fun _ ↦ trivial⟩
  | .update D X hDX => inferInstanceAs (MeasurableSingletonClass (PSCUpdateRand hp F D X hDX))

private def pscTrajCoord (hp : PSCParams) (F : Type u) (ops : ℕ → OpSpec hp.toRDCDSParams) :
    ℕ → Type u
  | 0 => PSCStateSpace hp F
  | t + 1 => pscOpCoord hp F (ops t)

private instance instFintypePscTrajCoord (hp : PSCParams) (F : Type u) [Fintype F]
    (ops : ℕ → OpSpec hp.toRDCDSParams) : (t : ℕ) → Fintype (pscTrajCoord hp F ops t)
  | 0 => inferInstanceAs (Fintype (PSCStateSpace hp F))
  | k + 1 => instFintypePscOpCoord hp F (ops k)

private instance instNonemptyPscTrajCoord (hp : PSCParams) (F : Type u) [Nonempty F]
    (ops : ℕ → OpSpec hp.toRDCDSParams) : (t : ℕ) → Nonempty (pscTrajCoord hp F ops t)
  | 0 => inferInstanceAs (Nonempty (PSCStateSpace hp F))
  | k + 1 => instNonemptyPscOpCoord hp F (ops k)

private instance instMeasurableSpacePscTrajCoord (hp : PSCParams) (F : Type u) [MeasurableSpace F]
    (ops : ℕ → OpSpec hp.toRDCDSParams) : (t : ℕ) → MeasurableSpace (pscTrajCoord hp F ops t)
  | 0 => inferInstanceAs (MeasurableSpace (PSCStateSpace hp F))
  | k + 1 => instMeasurableSpacePscOpCoord hp F (ops k)

private instance instMeasurableSingletonClassPscTrajCoord (hp : PSCParams) (F : Type u)
    [MeasurableSpace F] [MeasurableSingletonClass F] (ops : ℕ → OpSpec hp.toRDCDSParams) :
    (t : ℕ) → MeasurableSingletonClass (pscTrajCoord hp F ops t)
  | 0 => inferInstanceAs (MeasurableSingletonClass (PSCStateSpace hp F))
  | k + 1 => instMeasurableSingletonClassPscOpCoord hp F (ops k)

private def pscTrajStepUpdate (hp : PSCParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL) :
    (op : OpSpec hp.toRDCDSParams) → PSCStateSpace hp F → pscOpCoord hp F op →
      PSCStateSpace hp F
  | .read _ _, s, _ => s
  | .update D X hDX, s, u => s + pscStepNoise hp cn hB hL D X hDX u

private def pscTrajStateRec (hp : PSCParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL) (ops : ℕ → OpSpec hp.toRDCDSParams) :
    ∀ t : ℕ, (∀ i : Finset.Iic t, pscTrajCoord hp F ops i.1) → PSCStateSpace hp F
  | 0, f => f ⟨0, Finset.mem_Iic.2 le_rfl⟩
  | t + 1, f =>
    pscTrajStepUpdate hp cn hB hL (ops t)
      (pscTrajStateRec hp cn hB hL ops t
        (fun i ↦ f ⟨i.1, Finset.mem_Iic.2 ((Finset.mem_Iic.1 i.2).trans (Nat.le_succ t))⟩))
      (f ⟨t + 1, Finset.mem_Iic.2 le_rfl⟩)

private lemma pscOpStep_state_props (hp : PSCParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (op : OpSpec hp.toRDCDSParams)
    (S₀ : Ω → PSCStateSpace hp F) (U : Ω → pscOpCoord hp F op)
    (hS₀_meas : Measurable S₀) (hU_meas : Measurable U)
    (hS₀_unif : P.map S₀ = (PMF.uniformFintype (PSCStateSpace hp F)).toMeasure)
    (hindep : S₀ ⟂ᵢ[P] U) :
    let S₁ : Ω → PSCStateSpace hp F := fun ω ↦ pscTrajStepUpdate hp cn hB hL op (S₀ ω) (U ω)
    Measurable S₁ ∧ P.map S₁ = (PMF.uniformFintype (PSCStateSpace hp F)).toMeasure := by
  cases op with
  | read _ _ => exact ⟨hS₀_meas, hS₀_unif⟩
  | update D X hDX =>
    exact pscStepState_props hp cn hB hL P D X hDX S₀ U hS₀_meas hU_meas hS₀_unif hindep

private lemma pscOpStep_exists (hp : PSCParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (op : OpSpec hp.toRDCDSParams)
    (S₀ : Ω → PSCStateSpace hp F) (U : Ω → pscOpCoord hp F op)
    (hS₀_meas : Measurable S₀) (hU_meas : Measurable U)
    (hS₀_unif : P.map S₀ = (PMF.uniformFintype (PSCStateSpace hp F)).toMeasure)
    (hU_unif : P.map U = (PMF.uniformFintype (pscOpCoord hp F op)).toMeasure)
    (hindep : S₀ ⟂ᵢ[P] U) :
    let S₁ : Ω → PSCStateSpace hp F := fun ω ↦ pscTrajStepUpdate hp cn hB hL op (S₀ ω) (U ω)
    let hS₁ := pscOpStep_state_props hp cn hB hL P op S₀ U hS₀_meas hU_meas hS₀_unif hindep
    ∃ step : OperationStep.{u, v, u, u}
        (pscStorageState hp cn hB hL P (fun ω ↦ (S₀ ω).1) (fun ω ↦ (S₀ ω).2.1)
          (fun ω ↦ (S₀ ω).2.2) hS₀_meas hS₀_unif)
        (pscStorageState hp cn hB hL P (fun ω ↦ (S₁ ω).1) (fun ω ↦ (S₁ ω).2.1)
          (fun ω ↦ (S₁ ω).2.2) hS₁.1 hS₁.2),
      op.matchesOptimal step := by
  cases op with
  | read D hD =>
    obtain ⟨_, _, _, _, r, hdrop, hcost⟩ :=
      pscReadStep_exists hp cn hB hL P (fun ω ↦ (S₀ ω).1) (fun ω ↦ (S₀ ω).2.1)
        (fun ω ↦ (S₀ ω).2.2) hS₀_meas hS₀_unif D hD
    exact ⟨OperationStep.read r, hdrop, hcost⟩
  | update D X hDX =>
    obtain ⟨_, _, _, _, u, hdrop, hXeq, hcost⟩ :=
      pscUpdateStep_exists hp cn hB hL P D X hDX S₀ U hS₀_meas hU_meas hS₀_unif hU_unif hindep
    exact ⟨OperationStep.update u, hdrop, hXeq, hcost⟩

/-- Infinite-horizon operational trajectory achievability for `PSCParams`: for any sequence of
read/update operation requests `ops : ℕ → OpSpec p`, there exists a probability space and an
`RDCDSTrajectory` over `PSCStorage hp F` achieving optimal per-step download/upload cost at every
time slot `t`, `p.omega`-security at every time slot `t`, and the unconstrained server storage
bound `(1 - S / K_c) * L` at every time slot `t`. -/
theorem psc_trajectory_achievability (hp : PSCParams) {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (hcard : hp.toRDCDSParams.N + hp.spec₁.R_rows ≤ Fintype.card F)
    (ops : ℕ → OpSpec hp.toRDCDSParams) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Storage : Fin hp.toRDCDSParams.N → Type u) (_ : ∀ n, Fintype (Storage n))
      (_ : ∀ n, MeasurableSpace (Storage n)) (_ : ∀ n, MeasurableSingletonClass (Storage n))
      (traj : RDCDSTrajectory.{u, u, u, u} hp.toRDCDSParams F Ω P Storage),
      (∀ t : ℕ, (ops t).matchesOptimal (traj.step t)) ∧
      (∀ t : ℕ, ∀ 𝒳 : Finset (Fin hp.toRDCDSParams.N), 𝒳.card = hp.toRDCDSParams.omega →
        mutualInfoRV (fun ω (n : 𝒳) ↦ (traj.state t).stor n.1 ω)
          (traj.state t).msg P = 0) ∧
      (∀ t : ℕ, ∀ n : Fin hp.toRDCDSParams.N, hp.toRDCDSParams.S ≤ n.1 →
        shannonEntropyRVReal ((traj.state t).stor n) P / Real.log (Fintype.card F) ≤
          (1 - (hp.toRDCDSParams.S : ℝ) / hp.toRDCDSParams.K_c) * hp.toRDCDSParams.L) := by
  obtain ⟨cn⟩ := CauchyNodes.exists_of_card_le (F := F) hcard
  let Ω : Type u := ∀ t : ℕ, pscTrajCoord hp F ops t
  let P : Measure Ω :=
    Measure.infinitePiNat (fun t ↦ (PMF.uniformFintype (pscTrajCoord hp F ops t)).toMeasure)
  obtain ⟨hprob, h0, hstep_pi⟩ := infinitePi_uniform_props (pscTrajCoord hp F ops)
  let S : ℕ → Ω → PSCStateSpace hp F :=
    fun t ω ↦ pscTrajStateRec hp cn le_rfl hL ops t ((Finset.Iic t).restrict ω)
  have hindep_t : ∀ t : ℕ, S t ⟂ᵢ[P] (fun ω ↦ ω (t + 1)) := fun t ↦
    (hstep_pi t).2.2.comp
      (measurable_of_finite_singleton (pscTrajStateRec hp cn le_rfl hL ops t)) measurable_id
  have hS_props : ∀ t : ℕ,
      Measurable (S t) ∧ P.map (S t) = (PMF.uniformFintype (PSCStateSpace hp F)).toMeasure := by
    intro t
    induction t with
    | zero => exact ⟨measurable_pi_apply 0, h0⟩
    | succ k ih =>
      exact pscOpStep_state_props hp cn le_rfl hL P (ops k) (S k) (fun ω ↦ ω (k + 1))
        ih.1 (measurable_pi_apply (k + 1)) ih.2 (hindep_t k)
  let state : ℕ → StorageState hp.toRDCDSParams F Ω P (PSCStorage hp F) := fun t ↦
    pscStorageState hp cn le_rfl hL P (fun ω ↦ (S t ω).1) (fun ω ↦ (S t ω).2.1)
      (fun ω ↦ (S t ω).2.2) (hS_props t).1 (hS_props t).2
  have hstep_ex : ∀ t : ℕ,
      ∃ step : OperationStep.{u, u, u, u} (state t) (state (t + 1)),
        (ops t).matchesOptimal step := fun t ↦
    pscOpStep_exists hp cn le_rfl hL P (ops t) (S t) (fun ω ↦ ω (t + 1))
      (hS_props t).1 (measurable_pi_apply (t + 1)) (hS_props t).2 (hstep_pi t).2.1 (hindep_t t)
  let traj : RDCDSTrajectory.{u, u, u, u} hp.toRDCDSParams F Ω P (PSCStorage hp F) :=
    { state := state
      step := fun t ↦ Classical.choose (hstep_ex t) }
  refine ⟨Ω, inferInstance, P, hprob, PSCStorage hp F, inferInstance, inferInstance, inferInstance,
    traj, fun t ↦ Classical.choose_spec (hstep_ex t), ?_, ?_⟩
  · intro t 𝒳 h𝒳
    exact pscStorageState_omega_secure hp cn le_rfl hL P (fun ω ↦ (S t ω).1) (fun ω ↦ (S t ω).2.1)
      (fun ω ↦ (S t ω).2.2) (hS_props t).1 (hS_props t).2 𝒳 h𝒳
  · intro t n hn
    exact pscStorageState_unconstrained_storageBound hp cn le_rfl hL P (fun ω ↦ (S t ω).1)
      (fun ω ↦ (S t ω).2.1) (fun ω ↦ (S t ω).2.2) (hS_props t).1 (hS_props t).2 hn

end Trajectory

end Papers.arxiv_2511_08278

end
