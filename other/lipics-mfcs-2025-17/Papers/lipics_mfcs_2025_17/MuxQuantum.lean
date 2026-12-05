module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, and Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity Under Uncertainty", lipics-mfcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_17.Mux
public import Papers.lipics_mfcs_2025_17.QuantumCombinators
public import Papers.lipics_mfcs_2025_17.Sensitivity
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch

/-!
# Multiplexer Randomized and Quantum Complexity Under Uncertainty (Theorem 6)

Formalization of **Theorem 6** for `MUX_n`:
- Randomized bounds `2^n ≤ 3 · R_u(MUX_n) ≤ 3 · (2^n + n)` via a sensitive family of size `2^n`.
- Quantum lower bound `(1 - 2 √(2 / 9)) · √(2^n) ≤ 2 · Q_u(MUX_n)`.
- Quantum upper bound `Q_u(MUX_n) ≤ n + 64 · (⌊√(2^n)⌋ + 1)` via `n` classical-register selector
  queries followed by two controlled simulated 4-stage BBHT quantum searches.
-/

open scoped ENNReal NNReal

namespace Papers.lipics_mfcs_2025_17

open Cslib Cslib.Logic.Kleene

public section

/-! ### Sensitive Family of Size `2^n` for `MUX_n` -/

private theorem exists_sensitiveFamilyU_muxFun (n : ℕ) :
    ∃ (x : MuxIdx n → Value) (F : Finset (Finset (MuxIdx n))),
      IsSensitiveFamilyU (muxFun n) x F ∧ F.card = 2 ^ n := by
  classical
  let x : MuxIdx n → Value := fun q =>
    match q with
    | Sum.inl _ => .unknown
    | Sum.inr _ => .true
  let F : Finset (Finset (MuxIdx n)) := Finset.univ.image fun s : BitString n => {Sum.inr s}
  have hcard : F.card = 2 ^ n := by
    have hinj : Function.Injective (fun s : BitString n => ({Sum.inr s} : Finset (MuxIdx n))) := by
      intro s₁ s₂ h
      exact Sum.inr.inj (Finset.singleton_injective h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hhfx : hfExt (muxFun n) x = .true := by
    rw [hfExt_muxFun_eq_combineU]
    have hT : ∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .false :=
      ⟨fun _ => false,
        (by rw [mem_resolutions_iff]; intro i b h; cases b <;> cases h), Value.noConfusion⟩
    have hF : ¬∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .true := by
      rintro ⟨s, _, hs⟩; exact hs rfl
    simp only [hT, ite_true, hF, ite_false, combineU_self]
  refine ⟨x, F, ⟨?_, ?_⟩, hcard⟩
  · intro B hB
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hB
    refine ⟨Function.update x (Sum.inr s) .false, ?_, ?_⟩
    · intro q hq
      have hne : q ≠ Sum.inr s := by simpa using hq
      exact Function.update_of_ne hne _ _
    · rw [hhfx]
      intro htr
      rw [hfExt_eq_true_iff] at htr
      have hsres : s ∈ resolutions (fun i => Function.update x (Sum.inr s) .false (Sum.inl i)) := by
        rw [mem_resolutions_iff]
        intro i b h
        rw [Function.update_of_ne (by simp)] at h
        cases b <;> cases h
      have hF : ∃ u ∈ resolutions (fun i => Function.update x (Sum.inr s) .false (Sum.inl i)),
          Function.update x (Sum.inr s) .false (Sum.inr u) ≠ .true :=
        ⟨s, hsres, by simp⟩
      obtain ⟨y, hy, hfy⟩ :=
        (exists_resolutions_muxFun_eq n (Function.update x (Sum.inr s) .false) false).mpr hF
      have := htr y hy
      rw [hfy] at this
      exact absurd this (by decide)
  · intro B₁ h₁ B₂ h₂ hne
    obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp h₂
    have hs : s₁ ≠ s₂ := fun h => hne (by rw [h])
    change Disjoint ({Sum.inr s₁} : Finset (MuxIdx n)) {Sum.inr s₂}
    rw [Finset.disjoint_singleton]
    exact fun h => hs (Sum.inr.inj h)

/-! ### Quantum `O(2^(n/2))` Upper Bound for `MUX_n` -/

section MuxQuantumUpper

private abbrev OrW (N : ℕ) :=
  (Unit × Fin (Quantum.orRange N)) × Quantum.QueryBasis N (Unit × Fin (Quantum.orRange N))

private noncomputable def orSearch4 (N : ℕ) :=
  Quantum.twice (Quantum.orRange N + Quantum.orRange N) (Quantum.orSearch N)

private noncomputable def orSearch4Init (N : ℕ) :=
  Quantum.twiceInit (Quantum.orSearchInit N)

private noncomputable def orAccept4 (N : ℕ) :
    Finset (Fin N × Bool × (OrW N × Quantum.QueryBasis N (OrW N))) := by
  classical
  exact Finset.univ.filter fun (i, b, w, q) =>
    (i, b, w) ∈ Quantum.orAccept N ∨ Quantum.QueryBasis.equiv q ∈ Quantum.orAccept N

private theorem norm_orSearch4Init {N : ℕ} (hN : 0 < N) : ‖orSearch4Init N‖ = 1 :=
  Quantum.norm_twiceInit (Quantum.norm_orSearchInit hN)

private theorem measureProb_orSearch4_eq_zero {N : ℕ} (hN : 0 < N) (x : Fin N → Bool)
    (hx : ∀ i, x i = false) :
    Quantum.measureProb
      (Quantum.run (orSearch4 N) (orSearch4Init N) x
        ((Quantum.orRange N + Quantum.orRange N) + (Quantum.orRange N + Quantum.orRange N)))
      (orAccept4 N) = 0 := by
  classical
  have htw := Quantum.measureProb_run_twice (T := Quantum.orRange N + Quantum.orRange N)
    (U := Quantum.orSearch N) (Quantum.norm_orSearchInit hN) x (Quantum.orAccept N)
  have h1 : Quantum.measureProb
      (Quantum.run (Quantum.orSearch N) (Quantum.orSearchInit N) x
        (Quantum.orRange N + Quantum.orRange N))
      (Quantum.orAccept N) = 0 := by
    rw [Quantum.measureProb_run_orSearch hN]
    have hw : BitString.weight x = 0 := by
      rw [BitString.weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; simp [hx i]
    simp [hw, Quantum.searchAngle_zero]
  have heq_prob : Quantum.measureProb
      (Quantum.run (orSearch4 N) (orSearch4Init N) x
        ((Quantum.orRange N + Quantum.orRange N) + (Quantum.orRange N + Quantum.orRange N)))
      (orAccept4 N) = 1 - (1 - Quantum.measureProb
        (Quantum.run (Quantum.orSearch N) (Quantum.orSearchInit N) x
          (Quantum.orRange N + Quantum.orRange N))
        (Quantum.orAccept N)) ^ 2 := by
    refine (congrArg (Quantum.measureProb _) ?_).trans htw
    ext ⟨i, b, w, q⟩
    simp only [orAccept4, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [heq_prob, h1]
  norm_num

private theorem measureProb_orSearch4_ge {N : ℕ} (hN : 0 < N) (x : Fin N → Bool)
    (hx : ∃ i, x i = true) :
    (1 - (9 / 16 : ℝ) ^ 4 : ℝ) ≤
      Quantum.measureProb
        (Quantum.run (orSearch4 N) (orSearch4Init N) x
          ((Quantum.orRange N + Quantum.orRange N) + (Quantum.orRange N + Quantum.orRange N)))
        (orAccept4 N) := by
  classical
  have htw := Quantum.measureProb_run_twice (T := Quantum.orRange N + Quantum.orRange N)
    (U := Quantum.orSearch N) (Quantum.norm_orSearchInit hN) x (Quantum.orAccept N)
  set a := ∑ i with x i = true, Quantum.regProb
    (Quantum.run (Quantum.randomGrover N (Quantum.orRange N))
      (Quantum.randomGroverInit N (Quantum.orRange N)) x (Quantum.orRange N - 1)) i
  have hposR : 0 < Quantum.orRange N := Nat.mul_pos (by decide) (Nat.succ_pos _)
  have ha1 : a ≤ 1 := by
    have hst := Quantum.measureProb_run_orStage hN x
    have hle := Quantum.measureProb_le_measureProb_univ
      (Quantum.run (Quantum.orStage N) (Quantum.randomGroverInit N (Quantum.orRange N)) x
        (Quantum.orRange N))
      (Finset.univ.filter fun (_, b, _) => b = true)
    have hnorm : ‖Quantum.randomGroverInit N (Quantum.orRange N)‖ = 1 :=
      Quantum.norm_randomGroverInit hN hposR
    rw [Quantum.measureProb_univ, Quantum.norm_run, hnorm, one_pow, hst] at hle
    exact hle
  have h7 : (7 / 16 : ℝ) ≤ a := by
    refine (by norm_num : (7 / 16 : ℝ) ≤ 1 / 2 - 1 / (4 * 4)).trans ?_
    refine Quantum.le_sum_regProb_run_randomGrover hN (m := Quantum.orRange N) (by norm_num) ?_ x hx
    have h' : (N : ℝ) ≤ ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (Nat.lt_succ_sqrt' N).le
    calc
      (4 : ℝ) ^ 2 * N ≤ 4 ^ 2 * ((Nat.sqrt N + 1 : ℕ) : ℝ) ^ 2 := by gcongr
      _ = (Quantum.orRange N : ℝ) ^ 2 := by
            simp only [Quantum.orRange, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hrg := Quantum.sum_regProb_run_randomGrover hN (m := Quantum.orRange N)
    (T := Quantum.orRange N - 1) (by omega) x
  have hor : Quantum.measureProb
      (Quantum.run (Quantum.orSearch N) (Quantum.orSearchInit N) x
        (Quantum.orRange N + Quantum.orRange N))
      (Quantum.orAccept N) = 1 - (1 - a) ^ 2 := by
    rw [Quantum.measureProb_run_orSearch hN, ← hrg]
  have heq_prob : Quantum.measureProb
      (Quantum.run (orSearch4 N) (orSearch4Init N) x
        ((Quantum.orRange N + Quantum.orRange N) + (Quantum.orRange N + Quantum.orRange N)))
      (orAccept4 N) = 1 - (1 - Quantum.measureProb
        (Quantum.run (Quantum.orSearch N) (Quantum.orSearchInit N) x
          (Quantum.orRange N + Quantum.orRange N))
        (Quantum.orAccept N)) ^ 2 := by
    refine (congrArg (Quantum.measureProb _) ?_).trans htw
    ext ⟨i, b, w, q⟩
    simp only [orAccept4, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [heq_prob, hor]
  have h1ma : 0 ≤ 1 - a := by linarith
  have h1male : 1 - a ≤ 9 / 16 := by linarith
  have hpow4 : (1 - a) ^ 4 ≤ (9 / 16 : ℝ) ^ 4 := pow_le_pow_left₀ h1ma h1male 4
  have halg : 1 - (1 - (1 - (1 - a) ^ 2)) ^ 2 = 1 - (1 - a) ^ 4 := by ring
  rw [halg]
  linarith

private noncomputable def embedData {n : ℕ} {W : Type*} [Fintype W]
    (eData : BitString n ≃ Fin (2 ^ n)) :
    Quantum.ValueState (Fin (2 ^ n)) Bool W →ₗᵢ[ℂ] Quantum.ValueState (MuxIdx n) Bool W where
  toFun φ := WithLp.toLp 2 fun (q, b, w) =>
    match q with
    | Sum.inl _ => 0
    | Sum.inr s => φ.ofLp (eData s, b, w)
  map_add' φ₁ φ₂ := by
    ext ⟨q, b, w⟩
    cases q <;> simp
  map_smul' r φ := by
    ext ⟨q, b, w⟩
    cases q <;> simp
  norm_map' φ := by
    have hsq : ‖(WithLp.toLp 2 fun (q, b, w) =>
        match q with
        | Sum.inl _ => (0 : ℂ)
        | Sum.inr s => φ.ofLp (eData s, b, w) :
          Quantum.ValueState (MuxIdx n) Bool W)‖ ^ 2 = ‖φ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_sum_type]
      simp only [norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
      exact Fintype.sum_equiv eData _ _ fun _ => rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def sliceData {n : ℕ} {W : Type*}
    (eData : BitString n ≃ Fin (2 ^ n))
    (ψ : Quantum.ValueState (MuxIdx n) Bool W) : Quantum.ValueState (Fin (2 ^ n)) Bool W :=
  WithLp.toLp 2 fun (j, b, w) => ψ.ofLp (Sum.inr (eData.symm j), b, w)

private noncomputable def liftData {n : ℕ} {W : Type*} [Fintype W]
    (eData : BitString n ≃ Fin (2 ^ n))
    (U : Quantum.ValueState (Fin (2 ^ n)) Bool W →ₗᵢ[ℂ]
      Quantum.ValueState (Fin (2 ^ n)) Bool W) :
    Quantum.ValueState (MuxIdx n) Bool W →ₗᵢ[ℂ] Quantum.ValueState (MuxIdx n) Bool W where
  toFun ψ := WithLp.toLp 2 fun (q, b, w) =>
    match q with
    | Sum.inl i => ψ.ofLp (Sum.inl i, b, w)
    | Sum.inr s => (U (sliceData eData ψ)).ofLp (eData s, b, w)
  map_add' ψ₁ ψ₂ := by
    ext ⟨q, b, w⟩
    cases q with
    | inl i => rfl
    | inr s =>
      have hlin : sliceData eData (ψ₁ + ψ₂) = sliceData eData ψ₁ + sliceData eData ψ₂ := by
        ext ⟨j, c, u⟩; rfl
      change (U (sliceData eData (ψ₁ + ψ₂))).ofLp (eData s, b, w) =
        (U (sliceData eData ψ₁)).ofLp (eData s, b, w) +
        (U (sliceData eData ψ₂)).ofLp (eData s, b, w)
      rw [hlin, map_add, PiLp.add_apply]
  map_smul' r ψ := by
    ext ⟨q, b, w⟩
    cases q with
    | inl i => rfl
    | inr s =>
      have hlin : sliceData eData (r • ψ) = r • sliceData eData ψ := by
        ext ⟨j, c, u⟩; rfl
      change (U (sliceData eData (r • ψ))).ofLp (eData s, b, w) =
        r * (U (sliceData eData ψ)).ofLp (eData s, b, w)
      rw [hlin, map_smul, PiLp.smul_apply, smul_eq_mul]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (q, b, w) =>
        match q with
        | Sum.inl i => ψ.ofLp (Sum.inl i, b, w)
        | Sum.inr s => (U (sliceData eData ψ)).ofLp (eData s, b, w) :
          Quantum.ValueState (MuxIdx n) Bool W)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_sum_type]
      congr 1
      have hU := congrArg (· ^ 2) (U.norm_map (sliceData eData ψ))
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at hU
      calc
        ∑ s : BitString n, ∑ b : Bool, ∑ w : W, ‖(U (sliceData eData ψ)).ofLp (eData s, b, w)‖ ^ 2
            = ∑ j : Fin (2 ^ n), ∑ b : Bool, ∑ w : W, ‖(U (sliceData eData ψ)).ofLp (j, b,
              w)‖ ^ 2 :=
              Fintype.sum_equiv eData _ _ fun _ => rfl
        _ = ∑ j : Fin (2 ^ n), ∑ b : Bool, ∑ w : W, ‖(sliceData eData ψ).ofLp (j, b, w)‖ ^ 2 := hU
        _ = ∑ s : BitString n, ∑ b : Bool, ∑ w : W, ‖ψ.ofLp (Sum.inr s, b, w)‖ ^ 2 :=
              (Fintype.sum_equiv eData _ _ fun s => by simp [sliceData]).symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem runValue_liftData_embedData {n : ℕ} {W : Type*} [Fintype W]
    (eData : BitString n ≃ Fin (2 ^ n))
    (U : ℕ → Quantum.State (2 ^ n) W →ₗᵢ[ℂ] Quantum.State (2 ^ n) W)
    (ψ₀ : Quantum.State (2 ^ n) W) (y : MuxIdx n → Bool) (T : ℕ) :
    Quantum.runValue Quantum.phaseStep (fun t => liftData eData (U t))
        (embedData eData ψ₀) y T =
      embedData eData (Quantum.run U ψ₀ (fun j => y (Sum.inr (eData.symm j))) T) := by
  have hlift : ∀ (V : Quantum.State (2 ^ n) W →ₗᵢ[ℂ] Quantum.State (2 ^ n) W)
      (φ : Quantum.State (2 ^ n) W),
      liftData eData V (embedData eData φ) = embedData eData (V φ) := by
    intro V φ
    have hslice : sliceData eData (embedData eData φ) = φ := by
      ext ⟨j, b, w⟩
      change φ.ofLp (eData (eData.symm j), b, w) = φ.ofLp (j, b, w)
      simp
    ext ⟨q, b, w⟩
    cases q with
    | inl i => rfl
    | inr s =>
      change (V (sliceData eData (embedData eData φ))).ofLp (eData s, b, w) = _
      rw [hslice]
      rfl
  have hvo : ∀ (φ : Quantum.State (2 ^ n) W),
      Quantum.valueOracle Quantum.phaseStep y (embedData eData φ) =
        embedData eData (Quantum.valueOracle Quantum.phaseStep
          (fun j => y (Sum.inr (eData.symm j))) φ) := by
    intro φ
    ext ⟨q, b, w⟩
    rw [Quantum.valueOracle_apply, Quantum.phaseStep_apply]
    cases q with
    | inl i => simp [embedData]
    | inr s =>
      change (if b && y (Sum.inr s) then (-1 : ℂ) else 1) * φ.ofLp (eData s, b, w) =
        (Quantum.valueOracle Quantum.phaseStep
          (fun j => y (Sum.inr (eData.symm j))) φ).ofLp (eData s, b, w)
      rw [Quantum.valueOracle_apply, Quantum.phaseStep_apply]
      simp
  rw [← Quantum.runValue_phaseStep]
  induction T with
  | zero =>
    simp only [Quantum.runValue, hlift]
  | succ t ih =>
    simp only [Quantum.runValue, ih, hvo, hlift]

/-- Swap the active `ZMod 3` register with coordinate `j` of a `Fin n → ZMod 3` register. -/
private def swapValRegPerm {ι W : Type*} {n : ℕ} (j : Fin n) :
    Equiv.Perm (ι × ZMod 3 × (W × ((ι × ZMod 3) × (Fin n → ZMod 3)))) where
  toFun := fun (idx, u, w, p, g) => (idx, g j, w, p, Function.update g j u)
  invFun := fun (idx, u, w, p, g) => (idx, g j, w, p, Function.update g j u)
  left_inv := fun ⟨idx, u, w, p, g⟩ => by
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
  right_inv := fun ⟨idx, u, w, p, g⟩ => by
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self]

/-- Swap the active `(idx, u)` pair with the parked `(i, v)` pair inside the workspace. -/
private def swapActiveParkedPerm {ι V W G : Type*} :
    Equiv.Perm (ι × V × (W × ((ι × V) × G))) where
  toFun := fun (idx, u, w, (i, v), g) => (i, v, w, (idx, u), g)
  invFun := fun (i, v, w, (idx, u), g) => (idx, u, w, (i, v), g)
  left_inv := fun ⟨_, _, _, ⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨_, _, _, ⟨_, _⟩, _⟩ => rfl

/-- Step permutation for Stage 0: swap `u` into `g j` and swap query index `Sum.inl j` with
`Sum.inl j'`. -/
private def stage0StepPerm {W : Type*} {n : ℕ} (j j' : Fin n) :
    Equiv.Perm (MuxIdx n × ZMod 3 × (W × ((MuxIdx n × ZMod 3) × (Fin n → ZMod 3)))) :=
  (swapValRegPerm j).trans
    (Equiv.prodCongr (Equiv.swap (Sum.inl j : MuxIdx n) (Sum.inl j')) (Equiv.refl _))

/-- Quantum `O(2^(n/2))` upper bound for `MUX_n`:
`Q_u(MUX_n) ≤ n + 64 * (⌊√(2^n)⌋ + 1)`. -/
theorem quantumComplexityU_muxFun_le (n : ℕ) :
    quantumComplexityU (1 / 3) (muxFun n) ≤ n + 64 * (Nat.sqrt (2 ^ n) + 1) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Nonempty (MuxIdx 0) := ⟨Sum.inr Fin.elim0⟩
    obtain ⟨T, hT, hTle⟩ :=
      exists_computesQuantumU_le_card (by norm_num : (0 : ℝ) ≤ 1 / 3) (muxFun 0)
    have hq := (quantumComplexityU_le_of_computes hT).trans hTle
    rw [card_muxIdx] at hq
    exact hq.trans (by simp)
  set N := 2 ^ n
  have hN : 0 < N := Nat.two_pow_pos n
  let eData : BitString n ≃ Fin N :=
    Fintype.equivFinOfCardEq (by simp [BitString, N])
  let T_or4 : ℕ :=
    (Quantum.orRange N + Quantum.orRange N) + (Quantum.orRange N + Quantum.orRange N)
  have hT_or4 : T_or4 = 16 * (Nat.sqrt N + 1) := by
    dsimp only [T_or4, Quantum.orRange]
    ring
  let W_or4 := OrW N × Quantum.QueryBasis N (OrW N)
  let W_sim := Bool × W_or4
  let W_both := W_sim × W_sim × (MuxIdx n × ZMod 3)
  let U_emb : ℕ → Quantum.ValueState (MuxIdx n) Bool W_or4 →ₗᵢ[ℂ]
      Quantum.ValueState (MuxIdx n) Bool W_or4 :=
    fun t => liftData eData (orSearch4 N t)
  let ψ_emb := embedData eData (orSearch4Init N)
  have hψ_emb_norm : ‖ψ_emb‖ = 1 :=
    (embedData eData).norm_map (orSearch4Init N) |>.trans (norm_orSearch4Init hN)
  let G := Fin n → ZMod 3
  let predT : G → MuxIdx n → Value → Bool := fun g q v =>
    match q with
    | Sum.inl _ => false
    | Sum.inr s => decide (s ∈ resolutions (fun j => zmod3ToValue (g j)) ∧ v ≠ .false)
  let predF : G → MuxIdx n → Value → Bool := fun g q v =>
    match q with
    | Sum.inl _ => false
    | Sum.inr s => decide (s ∈ resolutions (fun j => zmod3ToValue (g j)) ∧ v ≠ .true)
  obtain ⟨ψ_simT, U_simT, hnormT, hampT⟩ :=
    exists_sim_phaseStep_by_valueStepZMod3_family predT U_emb ψ_emb T_or4
  obtain ⟨ψ_simF, U_simF, hnormF, hampF⟩ :=
    exists_sim_phaseStep_by_valueStepZMod3_family predF U_emb ψ_emb T_or4
  obtain ⟨ψ_both, U_both, hnormBoth, hampBoth⟩ :=
    exists_seq_value_family valueStepZMod3 U_simT ψ_simT (2 * T_or4) U_simF ψ_simF (2 * T_or4)
  have hψ_both_norm : ‖ψ_both‖ = 1 := by
    rw [hnormBoth, hnormT, hnormF, hψ_emb_norm, mul_one]
  set T_both : ℕ := 2 * T_or4 + 2 * T_or4
  have hT_both : T_both = 64 * (Nat.sqrt N + 1) := by
    dsimp only [T_both]
    omega
  let j0 : Fin n := ⟨0, hn⟩
  let jLast : Fin n := ⟨n - 1, by omega⟩
  let ψ_init : Quantum.ValueState (MuxIdx n) (ZMod 3)
      (W_both × ((MuxIdx n × ZMod 3) × G)) :=
    WithLp.toLp 2 fun (idx, u, w, (i, v), g) =>
      if idx = Sum.inl j0 ∧ u = 0 ∧ g = 0 then ψ_both.ofLp (i, v, w) else 0
  have hψ_init_norm : ‖ψ_init‖ = 1 := by
    have hsq : ‖ψ_init‖ ^ 2 = ‖ψ_both‖ ^ 2 := by
      let e : (MuxIdx n × ZMod 3 × (W_both × ((MuxIdx n × ZMod 3) × G))) ≃
          ((MuxIdx n × ZMod 3 × G) × (MuxIdx n × ZMod 3 × W_both)) :=
        { toFun := fun (idx, u, w, (i, v), g) => ((idx, u, g), (i, v, w))
          invFun := fun ((idx, u, g), (i, v, w)) => (idx, u, w, (i, v), g)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      simp only [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_equiv e _
          (fun q => ‖if q.1 = (Sum.inl j0, 0, 0) then ψ_both.ofLp q.2 else 0‖ ^ 2)
          (fun ⟨idx, u, w, ⟨i, v⟩, g⟩ => by
            simp only [e, Equiv.coe_fn_mk, ψ_init, Prod.mk.injEq]),
        Fintype.sum_prod_type, Finset.sum_eq_single (Sum.inl j0, (0 : ZMod 3), (0 : G))]
      · simp only [ite_true]
        convert rfl
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (Finset.mem_univ _) h
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hψ_both_norm
  let U_full : ℕ → Quantum.ValueState (MuxIdx n) (ZMod 3) (_ × ((MuxIdx n × ZMod 3) × G)) →ₗᵢ[ℂ]
      Quantum.ValueState (MuxIdx n) (ZMod 3) (_ × ((MuxIdx n × ZMod 3) × G)) := fun t =>
    if h0 : t = 0 then LinearIsometry.id
    else if hlt : t < n then
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (stage0StepPerm ⟨t - 1, by omega⟩ ⟨t, hlt⟩)).toLinearIsometry
    else if heq : t = n then
      (controlledValue (fun (_, g) => U_both g 0)).comp
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapActiveParkedPerm).toLinearIsometry.comp
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (swapValRegPerm jLast)).toLinearIsometry)
    else controlledValue (fun (_, g) => U_both g (t - n))
  let prefixG (x : MuxIdx n → Value) (t : ℕ) : G :=
    fun r => if r.1 < t then valueToZMod3 (x (Sum.inl r)) else 0
  let stage0State (x : MuxIdx n → Value) (t : ℕ) (ht : t < n) :
      Quantum.ValueState (MuxIdx n) (ZMod 3) (W_both × ((MuxIdx n × ZMod 3) × G)) :=
    WithLp.toLp 2 fun (idx, u, w, (i, v), g) =>
      if idx = Sum.inl ⟨t, ht⟩ ∧ u = 0 ∧ g = prefixG x t then ψ_both.ofLp (i, v, w) else 0
  have hvo_apply : ∀ (x : MuxIdx n → Value)
      (ψ : Quantum.ValueState (MuxIdx n) (ZMod 3) (W_both × ((MuxIdx n × ZMod 3) × G)))
      idx u w p g,
      (Quantum.valueOracle valueStepZMod3 x ψ).ofLp (idx, u, w, p, g) =
        ψ.ofLp (idx, u - valueToZMod3 (x idx), w, p, g) := by
    intro x ψ idx u w p g
    rw [Quantum.valueOracle_apply]
    exact Quantum.addStep_apply (valueToZMod3 (x idx)) _ u
  have hstage0 : ∀ (x : MuxIdx n → Value) (t : ℕ) (ht : t < n),
      Quantum.runValue valueStepZMod3 U_full ψ_init x t = stage0State x t ht := by
    intro x t
    induction t with
    | zero =>
      intro ht
      simp only [Quantum.runValue, U_full, dite_true, LinearIsometry.id_apply]
      ext ⟨idx, u, w, ⟨i, v⟩, g⟩
      have hpg0 : prefixG x 0 = 0 := funext fun r => by simp [prefixG]; rfl
      simp [ψ_init, stage0State, j0, hpg0]
    | succ t ih =>
      intro ht
      have hprev : t < n := Nat.lt_of_succ_lt ht
      rw [Quantum.runValue, ih hprev]
      have hne0 : t + 1 ≠ 0 := Nat.succ_ne_zero t
      simp only [U_full, hne0, dite_false, ht, dite_true,
        LinearIsometryEquiv.coe_toLinearIsometry]
      ext ⟨idx, u, w, ⟨i, v⟩, g⟩
      change (Quantum.valueOracle valueStepZMod3 x (stage0State x t hprev)).ofLp
          ((stage0StepPerm ⟨t, hprev⟩ ⟨t + 1, ht⟩).symm (idx, u, w, (i, v), g)) = _
      set idx' := Equiv.swap (Sum.inl ⟨t, hprev⟩ : MuxIdx n) (Sum.inl ⟨t + 1, ht⟩) idx
      have hsymm : (stage0StepPerm ⟨t, hprev⟩ ⟨t + 1, ht⟩).symm (idx, u, w, (i, v), g) =
          (idx', g ⟨t, hprev⟩, w, (i, v), Function.update g ⟨t, hprev⟩ u) := rfl
      rw [hsymm, hvo_apply]
      change (if idx' = Sum.inl ⟨t, hprev⟩ ∧
          g ⟨t, hprev⟩ - valueToZMod3 (x idx') = 0 ∧
          Function.update g ⟨t, hprev⟩ u = prefixG x t then ψ_both.ofLp (i, v, w) else 0) =
        if idx = Sum.inl ⟨t + 1, ht⟩ ∧ u = 0 ∧ g = prefixG x (t + 1) then
          ψ_both.ofLp (i, v, w)
        else 0
      refine if_congr ?_ rfl rfl
      have hidx_iff : idx' = Sum.inl ⟨t, hprev⟩ ↔ idx = Sum.inl ⟨t + 1, ht⟩ := by
        dsimp only [idx']
        constructor
        · intro h
          have h2 := congrArg (Equiv.swap (Sum.inl ⟨t, hprev⟩ : MuxIdx n) (Sum.inl ⟨t + 1, ht⟩)) h
          simpa using h2
        · intro h; subst h; simp
      constructor
      · rintro ⟨hidx, hgt, hupd⟩
        have hidx1 : idx = Sum.inl ⟨t + 1, ht⟩ := hidx_iff.mp hidx
        have hgt_eq : g ⟨t, hprev⟩ = valueToZMod3 (x (Sum.inl ⟨t, hprev⟩)) := by
          rw [hidx] at hgt
          exact sub_eq_zero.mp hgt
        have hu0 : u = 0 := by
          have := congrFun hupd ⟨t, hprev⟩
          simpa [prefixG] using this
        have hg_eq : g = prefixG x (t + 1) := by
          funext r
          by_cases hrt : r = ⟨t, hprev⟩
          · subst hrt
            simpa [prefixG] using hgt_eq
          · have h1 := congrFun hupd r
            rw [Function.update_of_ne hrt] at h1
            have hrne : r.1 ≠ t := fun h => hrt (Fin.ext h)
            dsimp only [prefixG] at h1 ⊢
            rw [h1]
            have hlt_iff : r.1 < t ↔ r.1 < t + 1 := by omega
            simp [hlt_iff]
        exact ⟨hidx1, hu0, hg_eq⟩
      · rintro ⟨rfl, rfl, rfl⟩
        have hidx' : idx' = Sum.inl ⟨t, hprev⟩ := by simp [idx']
        refine ⟨hidx', ?_, ?_⟩
        · rw [hidx']; simp [prefixG]
        · funext r
          by_cases hrt : r = ⟨t, hprev⟩
          · subst hrt; simp [prefixG]
          · rw [Function.update_of_ne hrt]
            have hrne : r.1 ≠ t := fun h => hrt (Fin.ext h)
            dsimp only [prefixG]
            have hlt_iff : r.1 < t + 1 ↔ r.1 < t := by omega
            simp [hlt_iff]
  let gOf (x : MuxIdx n → Value) : G := fun r => valueToZMod3 (x (Sum.inl r))
  have hstage1_base (x : MuxIdx n → Value) :
      ∀ (p : MuxIdx n × ZMod 3) (g : G),
        sliceValue (p, g) (Quantum.runValue valueStepZMod3 U_full ψ_init x n) =
          if p = (Sum.inl jLast, 0) ∧ g = gOf x then U_both (gOf x) 0 ψ_both else 0 := by
    intro p g
    have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    have hrun_n : Quantum.runValue valueStepZMod3 U_full ψ_init x n =
        U_full n (Quantum.valueOracle valueStepZMod3 x (stage0State x (n - 1) (by omega))) := by
      have h1 : Quantum.runValue valueStepZMod3 U_full ψ_init x n =
          Quantum.runValue valueStepZMod3 U_full ψ_init x ((n - 1) + 1) :=
        congrArg (Quantum.runValue valueStepZMod3 U_full ψ_init x) hn_eq.symm
      rw [h1, Quantum.runValue, hstage0 x (n - 1) (by omega), hn_eq]
    rw [hrun_n]
    have hne0 : n ≠ 0 := Nat.ne_of_gt hn
    simp only [U_full, hne0, lt_irrefl, dite_false, dite_true,
      LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      sliceValue_controlledValue]
    set postSwap :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapActiveParkedPerm
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (swapValRegPerm jLast)
          (Quantum.valueOracle valueStepZMod3 x (stage0State x (n - 1) (by omega))))
    have hslice_post : sliceValue (p, g) postSwap =
        if p = (Sum.inl jLast, 0) ∧ g = gOf x then ψ_both else 0 := by
      ext ⟨i, v, w⟩
      have hps : (sliceValue (p, g) postSwap).ofLp (i, v, w) =
          (Quantum.valueOracle valueStepZMod3 x (stage0State x (n - 1) (by omega))).ofLp
            ((swapValRegPerm jLast).symm (swapActiveParkedPerm.symm (i, v, w, p, g))) := by
        rw [sliceValue_apply]; rfl
      rw [hps]
      rcases p with ⟨idx, u⟩
      have hsymm : (swapValRegPerm jLast).symm (swapActiveParkedPerm.symm (i, v, w, (idx, u), g)) =
          (idx, g jLast, w, (i, v), Function.update g jLast u) := rfl
      rw [hsymm, hvo_apply]
      change (if idx = Sum.inl jLast ∧
          g jLast - valueToZMod3 (x idx) = 0 ∧
          Function.update g jLast u = prefixG x (n - 1) then ψ_both.ofLp (i, v, w) else 0) =
        (if (idx, u) = (Sum.inl jLast, 0) ∧ g = gOf x then ψ_both else 0).ofLp (i, v, w)
      have hcond : (idx = Sum.inl jLast ∧ g jLast - valueToZMod3 (x idx) = 0 ∧
          Function.update g jLast u = prefixG x (n - 1)) ↔
          ((idx, u) = (Sum.inl jLast, 0) ∧ g = gOf x) := by
        constructor
        · rintro ⟨rfl, hgl, hupd⟩
          have hu0 : u = 0 := by
            have := congrFun hupd jLast
            simpa [prefixG, jLast] using this
          have hgl_eq : g jLast = valueToZMod3 (x (Sum.inl jLast)) := sub_eq_zero.mp hgl
          have hg_eq : g = gOf x := by
            funext r
            by_cases hr : r = jLast
            · subst hr; exact hgl_eq
            · have h1 := congrFun hupd r
              rw [Function.update_of_ne hr] at h1
              have hrlt : r.1 < n - 1 := by
                have := r.isLt
                have hne : r.1 ≠ n - 1 := fun h => hr (Fin.ext h)
                omega
              simpa [prefixG, gOf, hrlt] using h1
          exact ⟨Prod.ext rfl hu0, hg_eq⟩
        · rintro ⟨hp, rfl⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          refine ⟨rfl, by simp [gOf], ?_⟩
          funext r
          by_cases hr : r = jLast
          · subst hr; simp [prefixG, jLast]
          · rw [Function.update_of_ne hr]
            have hrlt : r.1 < n - 1 := by
              have := r.isLt
              have hne : r.1 ≠ n - 1 := fun h => hr (Fin.ext h)
              omega
            simp [prefixG, gOf, hrlt]
      by_cases h2 : (idx, u) = (Sum.inl jLast, 0) ∧ g = gOf x
      · have h1 := hcond.mpr h2
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
      · have h1 : ¬(idx = Sum.inl jLast ∧ g jLast - valueToZMod3 (x idx) = 0 ∧
            Function.update g jLast u = prefixG x (n - 1)) := fun h => h2 (hcond.mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
        rfl
    rw [hslice_post]
    split_ifs with h
    · rw [h.2]
    · simp
  have hstage1 (x : MuxIdx n → Value) (s : ℕ) :
      ∀ (p : MuxIdx n × ZMod 3) (g : G),
        sliceValue (p, g) (Quantum.runValue valueStepZMod3 U_full ψ_init x (n + s)) =
          if p = (Sum.inl jLast, 0) ∧ g = gOf x then
            Quantum.runValue valueStepZMod3 (U_both (gOf x)) ψ_both x s
          else 0 := by
    induction s with
    | zero =>
      simpa only [Nat.add_zero, Quantum.runValue] using hstage1_base x
    | succ s ih =>
      intro p g
      have hne0 : n + s + 1 ≠ 0 := by omega
      have hnotlt : ¬(n + s + 1 < n) := by omega
      have hnen : n + s + 1 ≠ n := by omega
      have hsub : n + s + 1 - n = s + 1 := by omega
      rw [← Nat.add_assoc, Quantum.runValue]
      simp only [U_full, hne0, hnotlt, hnen, dite_false, hsub, sliceValue_controlledValue,
        sliceValue_valueOracle, ih p g]
      split_ifs with h
      · rw [h.2, Quantum.runValue]
      · simp
  let isAcc : (MuxIdx n × ZMod 3 × (Bool × (OrW N × Quantum.QueryBasis N (OrW N)))) → Bool :=
    fun (q, v, c, w) =>
      match q with
      | Sum.inl _ => false
      | Sum.inr s => decide (v = 0 ∧ (eData s, c, w) ∈ orAccept4 N)
  let outFull : (MuxIdx n × ZMod 3 × ((_ × _ × (MuxIdx n × ZMod 3)) ×
      ((MuxIdx n × ZMod 3) × G))) → Value :=
    fun (i, v, (w₁, w₂, (i', v')), (_, _)) =>
      combineU (Value.ofBool (isAcc (i', v', w₁))) (Value.ofBool (!(isAcc (i, v, w₂))))
  have hcomp : ComputesQuantumU (1 / 3) (muxFun n) (n + T_both) := by
    refine computesQuantumU_of_fintype U_full ψ_init hψ_init_norm outFull fun x => ?_
    rw [Quantum.measureOut_eq_ofReal_measureProb]
    refine ENNReal.ofReal_le_ofReal ?_
    set φFull := Quantum.runValue valueStepZMod3 U_full ψ_init x (n + T_both)
    set φBoth := Quantum.runValue valueStepZMod3 (U_both (gOf x)) ψ_both x T_both
    set φT := Quantum.runValue valueStepZMod3 (U_simT (gOf x)) ψ_simT x (2 * T_or4)
    set φF := Quantum.runValue valueStepZMod3 (U_simF (gOf x)) ψ_simF x (2 * T_or4)
    let outBoth : (MuxIdx n × ZMod 3 × W_both) → Value :=
      fun (i, v, (w₁, w₂, (i', v'))) =>
        combineU (Value.ofBool (isAcc (i', v', w₁))) (Value.ofBool (!(isAcc (i, v, w₂))))
    have hprob_eq : Quantum.measureProb φFull
        (Finset.univ.filter fun p => outFull p = hfExt (muxFun n) x) =
        Quantum.measureProb φBoth
          (Finset.univ.filter fun q => outBoth q = hfExt (muxFun n) x) := by
      let e : (MuxIdx n × ZMod 3 × (W_both × ((MuxIdx n × ZMod 3) × G))) ≃
          (((MuxIdx n × ZMod 3) × G) × (MuxIdx n × ZMod 3 × W_both)) :=
        { toFun := fun (i, v, w, pg) => (pg, (i, v, w))
          invFun := fun (pg, (i, v, w)) => (i, v, w, pg)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      simp only [Quantum.measureProb, Finset.sum_filter]
      rw [Fintype.sum_equiv e _
          (fun r => if outBoth r.2 = hfExt (muxFun n) x then
              ‖(sliceValue r.1 φFull).ofLp r.2‖ ^ 2 else 0)
          (fun ⟨i, v, w, pg⟩ => by simp only [e, Equiv.coe_fn_mk, sliceValue_apply]; rfl),
        Fintype.sum_prod_type, Finset.sum_eq_single ((Sum.inl jLast, (0 : ZMod 3)), gOf x)]
      · refine Finset.sum_congr rfl fun q _ => ?_
        have hs := hstage1 x T_both (Sum.inl jLast, 0) (gOf x)
        simp only [and_self, ite_true] at hs
        rw [hs]
      · rintro ⟨p, g⟩ _ hne
        have hs := hstage1 x T_both p g
        have hnot : ¬(p = (Sum.inl jLast, 0) ∧ g = gOf x) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
        simp only [hnot, ite_false] at hs
        change (∑ x_1, if outBoth x_1 = hfExt (muxFun n) x then
          ‖(sliceValue (p, g) (Quantum.runValue valueStepZMod3 U_full ψ_init x (n + T_both))).ofLp
            x_1‖ ^ 2 else 0) = 0
        simp [hs]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hprob_eq]
    let bT : Bool := decide (∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .false)
    let bF : Bool := decide (∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .true)
    have hhf : hfExt (muxFun n) x = combineU (Value.ofBool bT) (Value.ofBool (!bF)) := by
      rw [hfExt_muxFun_eq_combineU]
      by_cases hT : ∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .false <;>
        by_cases hF : ∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .true <;>
        simp [bT, bF, hT, hF]
    let S₁ := Finset.univ.filter fun q => isAcc q = bT
    let S₂ := Finset.univ.filter fun q => isAcc q = bF
    have hsub : (Finset.univ.filter fun q : MuxIdx n × ZMod 3 × (_ × _ × (MuxIdx n × ZMod 3)) =>
        (q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1) ∈ S₁ ∧ (q.1, q.2.1, q.2.2.2.1) ∈ S₂) ⊆
        (Finset.univ.filter fun q => outBoth q = hfExt (muxFun n) x) := by
      intro ⟨i, v, w₁, w₂, i', v'⟩ hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂, outBoth] at hq ⊢
      rw [hhf, hq.1, hq.2]
    have hge_prod : Quantum.measureProb φT S₁ * Quantum.measureProb φF S₂ ≤
        Quantum.measureProb φBoth
          (Finset.univ.filter fun q => outBoth q = hfExt (muxFun n) x) := by
      rw [← measureProb_seq_value φT φF φBoth (hampBoth (gOf x) x) S₁ S₂]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hsim_prob : ∀ (pred : G → MuxIdx n → Value → Bool)
        (φ_sim : Quantum.ValueState (MuxIdx n) (ZMod 3)
          (Bool × (OrW N × Quantum.QueryBasis N (OrW N))))
        (hamp : ∀ i v c w, φ_sim.ofLp (i, v, c, w) =
          if v = 0 then
            (Quantum.runValue Quantum.phaseStep U_emb ψ_emb
              (fun j => pred (gOf x) j (x j)) T_or4).ofLp (i, c, w)
          else 0),
        Quantum.measureProb φ_sim (Finset.univ.filter fun q => isAcc q = true) =
          Quantum.measureProb
            (Quantum.run (orSearch4 N) (orSearch4Init N)
              (fun j => pred (gOf x) (Sum.inr (eData.symm j)) (x (Sum.inr (eData.symm j)))) T_or4)
            (orAccept4 N) := by
      intro pred φ_sim hamp
      have hrun_emb := runValue_liftData_embedData eData (orSearch4 N) (orSearch4Init N)
        (fun j => pred (gOf x) j (x j)) T_or4
      set ψ_fin := Quantum.run (orSearch4 N) (orSearch4Init N)
        (fun j => pred (gOf x) (Sum.inr (eData.symm j)) (x (Sum.inr (eData.symm j)))) T_or4
      simp only [Quantum.measureProb, Finset.sum_filter]
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
      have hinl0 : ∑ i : Fin n, ∑ p : ZMod 3 × (Bool × _),
          (if isAcc (Sum.inl i, p) = true then ‖φ_sim.ofLp (Sum.inl i, p)‖ ^ 2 else 0) = 0 := by
        simp [isAcc]
      rw [hinl0, zero_add]
      conv_rhs =>
        rw [← Finset.univ_inter (orAccept4 N), ← Finset.sum_ite_mem Finset.univ (orAccept4 N),
          Fintype.sum_prod_type]
      refine Fintype.sum_equiv eData _ _ fun s => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : ZMod 3)]
      · rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => ?_
        have hamp0 := hamp (Sum.inr s) 0 c w
        simp only [ite_true] at hamp0
        dsimp only [U_emb, ψ_emb] at hamp0
        rw [hrun_emb] at hamp0
        have hemb : (embedData eData ψ_fin).ofLp (Sum.inr s, c, w) =
            ψ_fin.ofLp (eData s, c, w) := rfl
        rw [hamp0, hemb]
        simp [isAcc]
      · intro v _ hv
        simp [isAcc, hv]
      · intro h
        exact absurd (Finset.mem_univ 0) h
    have hnorm_φT : ‖φT‖ = 1 := by
      rw [Quantum.norm_runValue, hnormT, hψ_emb_norm]
    have hnorm_φF : ‖φF‖ = 1 := by
      rw [Quantum.norm_runValue, hnormF, hψ_emb_norm]
    have hcompl_prob : ∀ (φ : Quantum.ValueState (MuxIdx n) (ZMod 3)
          (Bool × (OrW N × Quantum.QueryBasis N (OrW N)))),
        ‖φ‖ = 1 →
        Quantum.measureProb φ (Finset.univ.filter fun q => isAcc q = false) =
          1 - Quantum.measureProb φ (Finset.univ.filter fun q => isAcc q = true) := by
      intro φ hφ
      have hdisj : Disjoint (Finset.univ.filter fun q => isAcc q = false)
          (Finset.univ.filter fun q => isAcc q = true) :=
        Finset.disjoint_filter.mpr fun q _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
      have hunion : (Finset.univ.filter fun q => isAcc q = false) ∪
          (Finset.univ.filter fun q => isAcc q = true) = Finset.univ := by
        ext q
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases isAcc q <;> simp
      have hsum := Finset.sum_union hdisj (f := fun q => ‖φ.ofLp q‖ ^ 2)
      rw [hunion] at hsum
      have huniv : ∑ q, ‖φ.ofLp q‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow]
      change Quantum.measureProb φ _ = _
      simp only [Quantum.measureProb] at *
      linarith
    have hres_g : (fun j => zmod3ToValue (gOf x j)) = fun j => x (Sum.inl j) :=
      funext fun j => zmod3ToValue_valueToZMod3 (x (Sum.inl j))
    have hboundT : (1 - (9 / 16 : ℝ) ^ 4) ≤ Quantum.measureProb φT S₁ := by
      have hprobT := hsim_prob predT φT (hampT (gOf x) x)
      by_cases hT : ∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .false
      · have hbT : bT = true := decide_eq_true hT
        have hS₁ : S₁ = Finset.univ.filter fun q => isAcc q = true := by
          dsimp only [S₁]; rw [hbT]
        rw [hS₁, hprobT]
        obtain ⟨s, hs, hxs⟩ := hT
        refine measureProb_orSearch4_ge hN _ ⟨eData s, ?_⟩
        simp [predT, hres_g, hs, hxs]
      · have hbT : bT = false := decide_eq_false hT
        have hS₁ : S₁ = Finset.univ.filter fun q => isAcc q = false := by
          dsimp only [S₁]; rw [hbT]
        rw [hS₁, hcompl_prob φT hnorm_φT, hprobT, measureProb_orSearch4_eq_zero hN]
        · norm_num
        · intro j
          simp only [predT, hres_g, decide_eq_false_iff_not]
          intro ⟨hs, hxs⟩
          exact hT ⟨eData.symm j, hs, hxs⟩
    have hboundF : (1 - (9 / 16 : ℝ) ^ 4) ≤ Quantum.measureProb φF S₂ := by
      have hprobF := hsim_prob predF φF (hampF (gOf x) x)
      by_cases hF : ∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .true
      · have hbF : bF = true := decide_eq_true hF
        have hS₂ : S₂ = Finset.univ.filter fun q => isAcc q = true := by
          dsimp only [S₂]; rw [hbF]
        rw [hS₂, hprobF]
        obtain ⟨s, hs, hxs⟩ := hF
        refine measureProb_orSearch4_ge hN _ ⟨eData s, ?_⟩
        simp [predF, hres_g, hs, hxs]
      · have hbF : bF = false := decide_eq_false hF
        have hS₂ : S₂ = Finset.univ.filter fun q => isAcc q = false := by
          dsimp only [S₂]; rw [hbF]
        rw [hS₂, hcompl_prob φF hnorm_φF, hprobF, measureProb_orSearch4_eq_zero hN]
        · norm_num
        · intro j
          simp only [predF, hres_g, decide_eq_false_iff_not]
          intro ⟨hs, hxs⟩
          exact hF ⟨eData.symm j, hs, hxs⟩
    have hmul : 1 - (1 / 3 : ℝ) ≤ (1 - (9 / 16 : ℝ) ^ 4) * (1 - (9 / 16 : ℝ) ^ 4) := by norm_num
    have hnn : (0 : ℝ) ≤ 1 - (9 / 16 : ℝ) ^ 4 := by norm_num
    exact hmul.trans ((mul_le_mul hboundT hboundF hnn (hnn.trans hboundT)).trans hge_prod)
  have hle := quantumComplexityU_le_of_computes hcomp
  omega

end MuxQuantumUpper

/-! ### Theorem 6: Deterministic, Randomized, and Quantum u-Query Complexity of `MUX_n` -/

/-- **Theorem 6**: For the Boolean multiplexer `MUX_n` on `n + 2^n` variables:
1. `D(MUX_n) = n + 1` and `D_u(MUX_n) = 2^n + n`;
2. `2^n ≤ 3 · R_u(MUX_n) ≤ 3 · (2^n + n)` (so `R_u(MUX_n) = Θ(2^n)`);
3. `(1 - 2 √(2 / 9)) · √(2^n) ≤ 2 · Q_u(MUX_n)` and
   `Q_u(MUX_n) ≤ n + 64 · (⌊√(2^n)⌋ + 1)` (so `Q_u(MUX_n) = Θ(2^(n/2))`). -/
theorem theorem_6_muxFun (n : ℕ) :
    DecisionTree.complexity (muxFun n) = n + 1 ∧
      complexityU (muxFun n) = 2 ^ n + n ∧
      (2 ^ n ≤ 3 * randomizedComplexityU (1 / 3) (muxFun n) ∧
        randomizedComplexityU (1 / 3) (muxFun n) ≤ 2 ^ n + n) ∧
      ((1 - 2 * Real.sqrt (2 / 9 : ℝ)) * Real.sqrt (2 ^ n : ℕ) ≤
        2 * quantumComplexityU (1 / 3) (muxFun n) ∧
        quantumComplexityU (1 / 3) (muxFun n) ≤ n + 64 * (Nat.sqrt (2 ^ n) + 1)) := by
  obtain ⟨x, F, hF, hcard⟩ := exists_sensitiveFamilyU_muxFun n
  have hR_lb : 2 ^ n ≤ 3 * randomizedComplexityU (1 / 3) (muxFun n) := by
    rw [← hcard]
    exact card_le_three_mul_randomizedComplexityU_of_isSensitiveFamilyU hF
  have hR_ub : randomizedComplexityU (1 / 3) (muxFun n) ≤ 2 ^ n + n := by
    rw [← complexityU_muxFun n]
    exact randomizedComplexityU_le_complexityU (1 / 3) (muxFun n)
  have hQ_lb : (1 - 2 * Real.sqrt (2 / 9 : ℝ)) * Real.sqrt (2 ^ n : ℕ) ≤
      2 * quantumComplexityU (1 / 3) (muxFun n) := by
    rw [← hcard]
    exact sqrt_card_le_quantumComplexityU_of_isSensitiveFamilyU hF
  exact ⟨complexity_muxFun n, complexityU_muxFun n, ⟨hR_lb, hR_ub⟩,
    ⟨hQ_lb, quantumComplexityU_muxFun_le n⟩⟩

end

end Papers.lipics_mfcs_2025_17
