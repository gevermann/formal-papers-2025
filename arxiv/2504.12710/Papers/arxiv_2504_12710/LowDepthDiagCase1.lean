module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Yang, Lihao Xu, Guojing Tian,
   Xiaoming Sun, "Quantum circuit synthesis with qudit phase gadget method", arXiv:2504.12710,
   https://arxiv.org/abs/2504.12710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12710.LowDepthDiagTree

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Depth Diagonal Unitary Synthesis — Cases 0 and 1 (Small-Ancilla Regime)

This module proves Case 0 (`n = 1`) and Case 1 (`2 ≤ n`, `m < 20 * n`) of the low-depth diagonal
unitary synthesis algorithm (Section 3.4 of arXiv:2504.12710), using the Singer-cycle partition
(`exists_projReps_singer_partition`), elementary `GL_t(𝔽_d)` circuits (`exists_gl_circuit`), and
cyclic-shift parallel `d`-ary Gray sweeps (`parallelGraySweep`).

## Main results

* `lowDepth_diagUnitary_case0` — exact depth-1, size-1 synthesis for `n = 1`.
* `lowDepth_diagUnitary_case1` — for `2 ≤ n` and `m < 20 * n`, clean-ancilla synthesis in depth
  `≤ 74000 * (d^(n - 1) / (n + m) + n * max 1 (Nat.clog 2 d))` and size `≤ 1130 * d^(n - 1)`.
-/

namespace Papers.arxiv_2504_12710

open scoped BigOperators Matrix ComplexConjugate

public section

/-! ### 1. Elementary arithmetic bounds for Case 1 -/

private theorem sq_add_one_le_four_mul_two_pow : ∀ s : ℕ, (s + 1) ^ 2 ≤ 4 * 2 ^ s
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | s + 3 => by
    have ih := sq_add_one_le_four_mul_two_pow (s + 2)
    have hpow : 2 ^ (s + 3) = 2 * 2 ^ (s + 2) := by rw [pow_succ']
    have hstep : 2 * (s + 2 + 1) ^ 2 = (s + 3 + 1) ^ 2 + (s ^ 2 + 4 * s + 2) := by ring
    omega

private theorem le_four_mul_two_pow_pred : ∀ t : ℕ, 1 ≤ t → t ≤ 4 * 2 ^ (t - 1)
  | 0, h => by omega
  | 1, _ => by norm_num
  | t + 2, _ => by
    have ih := le_four_mul_two_pow_pred (t + 1) (by omega)
    have hsub1 : t + 2 - 1 = (t + 1 - 1) + 1 := by omega
    rw [hsub1, pow_succ']
    omega

/-! ### 2. Case 0 (`n = 1`) -/

/-- **Case 0 (`n = 1`)**: any 1-qudit diagonal unitary is implemented cleanly by a single
`phaseGate` on data wire `0` (`depth = 1`, `size = 1`). -/
theorem lowDepth_diagUnitary_case0 {d m : ℕ} [NeZero d]
    (U : Matrix.unitaryGroup (Fin 1 → ZMod d) ℂ)
    (hU : IsDiagonalMatrix (U : Matrix (Fin 1 → ZMod d) (Fin 1 → ZMod d) ℂ)) :
    ∃ C : QuditCircuit d (1 + m),
      ImplementsUnitaryOnData C U ∧
      QuditCircuit.depth C = 1 ∧
      QuditCircuit.size C = 1 := by
  rcases exists_diagUnitary_of_isDiagonal U hU with ⟨φ, rfl⟩
  let C : QuditCircuit d (1 + m) :=
    QuditCircuit.ofGate (QuditGate.single ⟨0, by omega⟩ (phaseGate fun z ↦ φ fun _ ↦ z))
  refine ⟨C, ?_, by simp [C], by simp [C]⟩
  apply tracks_of_implementsDiag
  refine tracks_congr (tracks_phaseGate (initWireState d 1 m) ⟨0, by omega⟩
    (fun z ↦ φ fun _ ↦ z)) rfl ?_
  ext x
  have hdot : dotProduct (initWireState d 1 m ⟨0, by omega⟩) x = x 0 := by
    simp [initWireState_apply, dotProduct]
  rw [hdot]
  congr 1; ext i; rw [Fin.eq_zero i]

/-! ### 3. Vector split/combine bijection for `projReps d n` -/

/-- Combine a prefix `u : Fin s → ZMod d` and suffix `w : Fin t → ZMod d` (`s + t = n`) into a
vector in `Fin n → ZMod d`. -/
private def splitCombine {d s t n : ℕ} (hst : s + t = n)
    (u : Fin s → ZMod d) (w : Fin t → ZMod d) : Fin n → ZMod d :=
  fun j ↦ if hj : j.1 < s then u ⟨j.1, hj⟩ else w ⟨j.1 - s, by omega⟩

private theorem splitCombine_smul {d s t n : ℕ} (hst : s + t = n) (c : ZMod d)
    (u : Fin s → ZMod d) (w : Fin t → ZMod d) :
    c • splitCombine hst u w = splitCombine hst (c • u) (c • w) := by
  ext j; simp only [Pi.smul_apply, splitCombine]; split_ifs <;> rfl

private theorem splitCombine_add {d s t n : ℕ} (hst : s + t = n)
    (u₁ u₂ : Fin s → ZMod d) (w₁ w₂ : Fin t → ZMod d) :
    splitCombine hst u₁ w₁ + splitCombine hst u₂ w₂ = splitCombine hst (u₁ + u₂) (w₁ + w₂) := by
  ext j; simp only [Pi.add_apply, splitCombine]; split_ifs <;> rfl

private theorem splitCombine_mem_projReps {d s t n : ℕ} [NeZero d] (hst : s + t = n)
    (u : Fin s → ZMod d) {w : Fin t → ZMod d} (hw : w ∈ projReps d t) :
    splitCombine hst u w ∈ projReps d n := by
  rw [projReps_eq_biUnion_projRepsAt, Finset.mem_biUnion] at hw ⊢
  rcases hw with ⟨m', _, hm'⟩
  rw [mem_projRepsAt] at hm'
  refine ⟨⟨s + m'.1, by omega⟩, Finset.mem_univ _, ?_⟩
  rw [mem_projRepsAt]
  constructor
  · simp only [splitCombine, show ¬ s + m'.1 < s by omega, ↓reduceDIte]
    have hsub : (⟨s + m'.1 - s, by omega⟩ : Fin t) = m' := Fin.ext (by dsimp only; omega)
    rw [hsub]; exact hm'.1
  · intro j hj
    have hj_gt : s + m'.1 < j.1 := hj
    simp only [splitCombine, show ¬ j.1 < s by omega, ↓reduceDIte]
    exact hm'.2 ⟨j.1 - s, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))

private theorem splitCombine_injective {d s t n : ℕ} (hst : s + t = n) :
    Function.Injective
      (fun p : (Fin s → ZMod d) × (Fin t → ZMod d) ↦ splitCombine hst p.1 p.2) := by
  rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ h
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · have hi := congr_fun h ⟨i.1, by omega⟩
    simpa [splitCombine, i.2] using hi
  · have hj := congr_fun h ⟨s + j.1, by omega⟩
    simp only [splitCombine, show ¬ s + j.1 < s by omega, ↓reduceDIte] at hj
    have hidx : (⟨s + j.1 - s, by omega⟩ : Fin t) = j := Fin.ext (by dsimp only; omega)
    simpa [hidx] using hj

/-! ### 4. Case 1 (`2 ≤ n`, `m < 20 * n`) -/

/-- **Low-depth diagonal unitary synthesis — Case 1 (small ancilla regime, Section 3.4)**:
For prime `d`, `2 ≤ n`, and `m < 20 * n`, any `n`-qudit diagonal unitary `U` is implemented on the
data register (using `0` ancillas beyond the `m` idle wires) in depth
`≤ 74000 * (d^(n - 1) / (n + m) + n * max 1 (Nat.clog 2 d))` and size `≤ 1130 * d^(n - 1)`. -/
theorem lowDepth_diagUnitary_case1 {d n m : ℕ} [Fact (Nat.Prime d)]
    (hn : 2 ≤ n) (hm : m < 20 * n)
    (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ)
    (hU : IsDiagonalMatrix (U : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ)) :
    ∃ C : QuditCircuit d (n + m),
      ImplementsUnitaryOnData C U ∧
      QuditCircuit.depth C ≤
        74000 * (d ^ (n - 1) / (n + m) + n * max 1 (Nat.clog 2 d)) ∧
      QuditCircuit.size C ≤ 1130 * d ^ (n - 1) := by
  classical
  have hd : 1 < d := (Fact.out : Nat.Prime d).one_lt
  rcases exists_diagUnitary_of_isDiagonal U hU with ⟨φ, rfl⟩
  rcases exists_projRep_phase_decomp φ with ⟨θ, _, hdecomp⟩
  let θ' : (Fin n → ZMod d) → ZMod d → ℝ := fun v z ↦
    if v = Pi.single ⟨0, by omega⟩ 1 then θ v z + φ 0 else θ v z
  let s : ℕ := n / 2
  let t : ℕ := n - s
  have hs1 : 1 ≤ s := by omega
  have hst : s ≤ t := by omega
  have hts1 : t ≤ s + 1 := by omega
  have hst_eq : s + t = n := by omega
  -- Part 1: Synthesize all prefix representatives `projRepsAt d n r` for `r.1 < s`.
  have hpref_circuit :
      ∃ Cpref : QuditCircuit d (n + m),
        QuditCircuit.depth Cpref ≤ 3 * d ^ s ∧
        QuditCircuit.size Cpref ≤ 3 * d ^ s ∧
        Tracks Cpref (initWireState d n m) (initWireState d n m)
          (fun x ↦ ∑ r : Fin s, ∑ v ∈ projRepsAt d n ⟨r.1, by omega⟩,
            θ' v (dotProduct v x)) := by
    have hrec : ∀ k : ℕ, (hk : k ≤ s) →
        ∃ Ck : QuditCircuit d (n + m),
          QuditCircuit.depth Ck ≤ 2 * (∑ i ∈ Finset.range k, d ^ i) ∧
          QuditCircuit.size Ck ≤ 2 * (∑ i ∈ Finset.range k, d ^ i) ∧
          Tracks Ck (initWireState d n m) (initWireState d n m)
            (fun x ↦ ∑ r : Fin k, ∑ v ∈ projRepsAt d n ⟨r.1, by omega⟩,
              θ' v (dotProduct v x)) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨[], by simp, by simp, tracks_congr (tracks_nil _) rfl (by ext x; simp)⟩
      | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨Cprev, hDp, hZp, hTp⟩
        -- Handle index `k` (`projRepsAt d n ⟨k, _⟩`).
        have hstep_k :
            ∃ Ck1 : QuditCircuit d (n + m),
              QuditCircuit.depth Ck1 ≤ 2 * d ^ k ∧
              QuditCircuit.size Ck1 ≤ 2 * d ^ k ∧
              Tracks Ck1 (initWireState d n m) (initWireState d n m)
                (fun x ↦ ∑ v ∈ projRepsAt d n ⟨k, by omega⟩, θ' v (dotProduct v x)) := by
          by_cases hk0 : k = 0
          · subst hk0
            let C0 : QuditCircuit d (n + m) :=
              QuditCircuit.ofGate (QuditGate.single ⟨0, by omega⟩
                (phaseGate (θ' (Pi.single ⟨0, by omega⟩ 1))))
            refine ⟨C0, by simp [C0], by simp [C0], ?_⟩
            refine tracks_congr (tracks_phaseGate (initWireState d n m) ⟨0, by omega⟩ _) rfl ?_
            ext x
            have hsing : projRepsAt d n ⟨0, by omega⟩ = {Pi.single ⟨0, by omega⟩ 1} := by
              ext v
              rw [mem_projRepsAt, Finset.mem_singleton]
              constructor
              · rintro ⟨hv0, hvgt⟩
                ext j
                by_cases hj : j = ⟨0, by omega⟩
                · subst hj; simpa using hv0
                · have hlt : (⟨0, by omega⟩ : Fin n) < j :=
                    Fin.mk_lt_mk.mpr (by
                      have : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h); omega)
                  simp [hj, hvgt j hlt]
              · rintro rfl
                exact ⟨by simp, fun j hj ↦ Pi.single_eq_of_ne (ne_of_gt hj) _⟩
            rw [hsing, Finset.sum_singleton]
            simp [initWireState_apply, show 0 < n by omega]
          · have hk1 : 1 ≤ k := by omega
            let ctrl : Fin k → Fin (n + m) := fun i ↦ ⟨i.1, by omega⟩
            let tgt : Fin 1 → Fin (n + m) := fun _ ↦ ⟨k, by omega⟩
            have hctrl : Function.Injective ctrl := fun i j h ↦
              Fin.ext (by have := congr_arg Fin.val h; dsimp [ctrl] at this; exact this)
            have htgt : Function.Injective tgt := fun i j _ ↦ Subsingleton.elim i j
            have hdisj : ∀ i j, ctrl i ≠ tgt j := fun i j h ↦ by
              have := congr_arg Fin.val h; dsimp [ctrl, tgt] at this; omega
            let ang : Fin 1 → (Fin k → ZMod d) → ZMod d → ℝ := fun _ c z ↦
              θ' (padPrefix (by omega : k + 1 ≤ n) (Fin.snoc c 1)) z
            let Csw := parallelGraySweep hd hk1 hk1 ctrl tgt hctrl htgt hdisj ang
            refine ⟨Csw, by rw [depth_parallelGraySweep],
              by rw [size_parallelGraySweep], ?_⟩
            refine tracks_congr (tracks_parallelGraySweep hd hk1 hk1 ctrl tgt hctrl htgt hdisj
              (initWireState d n m) ang) rfl ?_
            ext x
            rw [Fin.sum_univ_one]
            have hvec : ∀ c : Fin k → ZMod d,
                initWireState d n m (tgt 0) + ∑ i : Fin k, c i • initWireState d n m (ctrl i) =
                  padPrefix (by omega : k + 1 ≤ n) (Fin.snoc c 1) := fun c ↦ by
              ext j
              simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tgt, ctrl,
                initWireState_apply, show k < n by omega, ↓reduceDIte, Pi.single_apply,
                padPrefix_apply]
              have hctrl_val : ∀ i : Fin k,
                  (if h : i.1 < n then
                    (Pi.single (⟨i.1, h⟩ : Fin n) (1 : ZMod d) : Fin n → ZMod d) else 0) j =
                    if i.1 = j.1 then 1 else 0 := fun i ↦ by
                simp only [show i.1 < n by omega, ↓reduceDIte, Pi.single_apply]
                by_cases h : j.1 = i.1
                · have hj : j = ⟨i.1, by omega⟩ := Fin.ext h
                  rw [hj]; simp only [↓reduceIte]
                · have hj : j ≠ ⟨i.1, by omega⟩ := fun heq ↦ h (congr_arg Fin.val heq)
                  have hne : i.1 ≠ j.1 := Ne.symm h
                  simp only [hj, hne, ↓reduceIte]
              simp_rw [hctrl_val]
              by_cases hjk : j.1 < k
              · have hne : j ≠ ⟨k, by omega⟩ := fun h ↦ by
                  have := congr_arg Fin.val h; dsimp only at this; omega
                have hsum : ∑ i : Fin k, c i * (if i.1 = j.1 then 1 else 0) = c ⟨j.1, hjk⟩ := by
                  rw [Finset.sum_eq_single ⟨j.1, hjk⟩]
                  · simp
                  · intro i _ hi
                    have hvi : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
                    simp [hvi]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                simp only [hne, ↓reduceIte, zero_add, hsum, show j.1 < k + 1 by omega, ↓reduceDIte]
                rw [show (⟨j.1, by omega⟩ : Fin (k + 1)) = (⟨j.1, hjk⟩ : Fin k).castSucc from rfl,
                  Fin.snoc_castSucc]
              · have hsum0 : ∑ i : Fin k, c i * (if i.1 = j.1 then 1 else 0) = 0 :=
                  Finset.sum_eq_zero fun i _ ↦ by
                    have hvi : i.1 ≠ j.1 := by omega
                    simp [hvi]
                rw [hsum0, add_zero]
                by_cases hje : j.1 = k
                · have hj : j = ⟨k, by omega⟩ := Fin.ext hje
                  simp only [hj, ↓reduceIte, show k < k + 1 by omega, ↓reduceDIte]
                  exact (Fin.snoc_last (α := fun _ ↦ ZMod d) (1 : ZMod d) c).symm
                · have hne : j ≠ ⟨k, by omega⟩ := fun h ↦ hje (congr_arg Fin.val h)
                  simp [hne, show ¬ j.1 < k + 1 by omega]
            simp_rw [hvec]
            let eb : (Fin k → ZMod d) ≃ {v // v ∈ projRepsAt d n ⟨k, by omega⟩} :=
              Equiv.ofBijective _ (padPrefix_snoc_one_bijective (d := d) ⟨k, by omega⟩)
            rw [← Finset.sum_attach (projRepsAt d n ⟨k, by omega⟩)]
            exact Equiv.sum_comp eb fun v ↦ θ' v.1 (dotProduct v.1 x)
        rcases hstep_k with ⟨Ck1, hDk1, hZk1, hTk1⟩
        refine ⟨Cprev ++ Ck1, ?_, ?_, ?_⟩
        · simp only [QuditCircuit.depth_append, Finset.sum_range_succ]; omega
        · simp only [QuditCircuit.size_append, Finset.sum_range_succ]; omega
        · refine tracks_congr (tracks_append hTp hTk1) rfl ?_
          ext x; simp only [Pi.add_apply, Fin.sum_univ_castSucc]; rfl
    rcases hrec s le_rfl with ⟨Cpref, hDp, hZp, hTp⟩
    have hsum_le : ∑ i ∈ Finset.range s, d ^ i ≤ d ^ s := by
      have hmul := mul_geom_sum_pow_eq d hd s
      have hle : ∑ i ∈ Finset.range s, d ^ i ≤ ∑ i ∈ Finset.range s, d ^ i * (d - 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (by omega)
      omega
    exact ⟨Cpref, by omega, by omega, hTp⟩
  -- Part 2: Singer-cycle partition of `projReps d t` into `B = (L + s - 1) / s` blocks!
  let L := (projReps d t).card
  let B := (L + s - 1) / s
  rcases exists_projReps_singer_partition (d := d) (s := s) (t := t) hs1 hst with
    ⟨k, hk, M, e, c, hMdet, hMrow⟩
  let wiresT : Fin t ↪ Fin (n + m) :=
    ⟨fun i ↦ ⟨s + i.1, by omega⟩, fun i j h ↦
      Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega)⟩
  let ctrl : Fin s → Fin (n + m) := fun i ↦ ⟨i.1, by omega⟩
  have hctrl_inj : Function.Injective ctrl := fun i j h ↦
    Fin.ext (by have := congr_arg Fin.val h; dsimp [ctrl] at this; exact this)
  -- Build each block circuit `Cblk b`: `Cgl ++ parallelGraySweep ++ Cgl.adjoint`.
  have hblock : ∀ b : Fin B,
      ∃ Cb : QuditCircuit d (n + m),
        QuditCircuit.depth Cb ≤ 28 * t ^ 2 + 2 * d ^ s ∧
        QuditCircuit.size Cb ≤ 28 * t ^ 2 + 2 * k b * d ^ s ∧
        Tracks Cb (initWireState d n m) (initWireState d n m)
          (fun x ↦ ∑ a : Fin (k b), ∑ u : Fin s → ZMod d,
            θ' (splitCombine hst_eq u (e ⟨b, a⟩).1)
              (dotProduct (splitCombine hst_eq u (e ⟨b, a⟩).1) x)) := by
    intro b
    rcases exists_gl_circuit wiresT (M b) (hMdet b) with ⟨Cgl, _, hDgl, hZgl, hTgl⟩
    let tgt : Fin (k b) → Fin (n + m) := fun a ↦ ⟨s + a.1, by
      have hkb : k b ≤ s := hk b
      omega⟩
    have htgt_inj : Function.Injective tgt := fun i j h ↦
      Fin.ext (by have := congr_arg Fin.val h; dsimp [tgt] at this; omega)
    have hdisj : ∀ i j, ctrl i ≠ tgt j := fun i j h ↦ by
      have := congr_arg Fin.val h; dsimp [ctrl, tgt] at this; omega
    let ang : Fin (k b) → (Fin s → ZMod d) → ZMod d → ℝ := fun a u z ↦
      let cinv : ZMod d := ((c ⟨b, a⟩)⁻¹ : (ZMod d)ˣ)
      θ' (splitCombine hst_eq (cinv • u) (e ⟨b, a⟩).1) (cinv * z)
    let Csw := parallelGraySweep hd hs1 (hk b) ctrl tgt hctrl_inj htgt_inj hdisj ang
    let Cb := Cgl ++ Csw ++ Cgl.adjoint
    refine ⟨Cb, ?_, ?_, ?_⟩
    · have hDa := QuditCircuit.depth_adjoint Cgl
      have hDsw : QuditCircuit.depth Csw = 2 * d ^ s := depth_parallelGraySweep ..
      simp only [Cb, QuditCircuit.depth_append, hDa, hDsw]
      omega
    · have hZa := QuditCircuit.size_adjoint_le Cgl
      have hZsw : QuditCircuit.size Csw = 2 * k b * d ^ s := size_parallelGraySweep ..
      simp only [Cb, QuditCircuit.size_append, hZsw]
      omega
    · let stM := applyWireMatrix wiresT (M b) (initWireState d n m)
      have hT1 := hTgl (initWireState d n m)
      have hT2 := tracks_parallelGraySweep hd hs1 (hk b) ctrl tgt hctrl_inj htgt_inj hdisj stM ang
      have hT3 := tracks_adjoint hT1
      refine tracks_congr (tracks_append (tracks_append hT1 hT2) hT3) rfl ?_
      ext x
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, add_zero]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      -- Compute `stM (tgt a) + ∑ i, u i • stM (ctrl i)` = `c p • splitCombine (c⁻¹ • u) (e p)`.
      have hstM_ctrl : ∀ i : Fin s, stM (ctrl i) = Pi.single ⟨i.1, by omega⟩ 1 := fun i ↦ by
        have hnot : ∀ j : Fin t, wiresT j ≠ ctrl i := fun j hj ↦ by
          have hv := congr_arg Fin.val hj
          have h1 : (wiresT j).1 = s + j.1 := rfl
          have h2 : (ctrl i).1 = i.1 := rfl
          omega
        rw [show stM (ctrl i) = initWireState d n m (ctrl i) from
          applyWireMatrix_of_not_mem wiresT (M b) (initWireState d n m) hnot]
        simp only [initWireState_apply, ctrl, show i.1 < n by omega, ↓reduceDIte]
      have hstM_tgt : stM (tgt a) = (c ⟨b, a⟩ : ZMod d) • splitCombine hst_eq 0 (e ⟨b, a⟩).1 := by
        let aT : Fin t := ⟨a.1, lt_of_lt_of_le a.2 (le_trans (hk b) hst)⟩
        have hwt : wiresT aT = tgt a := rfl
        rw [← hwt, show stM (wiresT aT) = ∑ j : Fin t, M b aT j • initWireState d n m (wiresT j)
          from applyWireMatrix_wire wiresT (M b) (initWireState d n m) aT]
        have hrow_a := hMrow ⟨b, a⟩
        ext q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, splitCombine, Pi.zero_apply]
        have hw_val : ∀ j : Fin t,
            initWireState d n m (wiresT j) q = if s + j.1 = q.1 then 1 else 0 := fun j ↦ by
          have hwj : wiresT j = ⟨s + j.1, by omega⟩ := rfl
          rw [hwj, initWireState_apply]
          simp only [show s + j.1 < n by omega, ↓reduceDIte, Pi.single_apply]
          by_cases hq : q.1 = s + j.1
          · have hqe : q = ⟨s + j.1, by omega⟩ := Fin.ext hq
            rw [hqe]; simp only [↓reduceIte]
          · have hqe : q ≠ ⟨s + j.1, by omega⟩ := fun heq ↦ hq (congr_arg Fin.val heq)
            have hne : s + j.1 ≠ q.1 := Ne.symm hq
            simp only [hqe, hne, ↓reduceIte]
        simp_rw [hw_val]
        by_cases hqs : q.1 < s
        · simp only [hqs, ↓reduceDIte, mul_zero]
          exact Finset.sum_eq_zero fun j _ ↦ by
            have hne : s + j.1 ≠ q.1 := by omega
            simp [hne]
        · simp only [hqs, ↓reduceDIte]
          let qT : Fin t := ⟨q.1 - s, by omega⟩
          rw [Finset.sum_eq_single qT]
          · have hsq : s + qT.1 = q.1 := by dsimp [qT]; omega
            simp only [hsq, ↓reduceIte, mul_one]
            have hq_row := congr_fun hrow_a qT
            simpa [aT] using hq_row
          · intro j _ hj
            have hne : s + j.1 ≠ q.1 := fun h ↦ hj (Fin.ext (by dsimp [qT]; omega))
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      have hlin : ∀ u : Fin s → ZMod d,
          stM (tgt a) + ∑ i : Fin s, u i • stM (ctrl i) =
            (c ⟨b, a⟩ : ZMod d) •
              splitCombine hst_eq ((((c ⟨b, a⟩)⁻¹ : (ZMod d)ˣ) : ZMod d) • u) (e ⟨b, a⟩).1 := by
        intro u
        rw [hstM_tgt]
        have hsum_u : ∑ i : Fin s, u i • stM (ctrl i) = splitCombine hst_eq u 0 := by
          ext q
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hstM_ctrl, Pi.single_apply,
            splitCombine, Pi.zero_apply]
          by_cases hqs : q.1 < s
          · simp only [hqs, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨q.1, hqs⟩]
            · simp
            · intro i _ hi
              have hne : q ≠ ⟨i.1, by omega⟩ := fun h ↦ hi (Fin.ext (by
                have := congr_arg Fin.val h; dsimp only at this; exact this.symm))
              simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp only [hqs, ↓reduceDIte]
            exact Finset.sum_eq_zero fun i _ ↦ by
              have hne : q ≠ ⟨i.1, by omega⟩ := fun h ↦ by
                have := congr_arg Fin.val h; dsimp only at this; omega
              simp [hne]
        rw [hsum_u, splitCombine_smul, splitCombine_smul, splitCombine_add, smul_zero, zero_add,
          add_zero]
        congr 1
        rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
      have hdot_cancel : ∀ u : Fin s → ZMod d,
          (((c ⟨b, a⟩)⁻¹ : (ZMod d)ˣ) : ZMod d) *
            dotProduct (stM (tgt a) + ∑ i : Fin s, u i • stM (ctrl i)) x =
            dotProduct
              (splitCombine hst_eq ((((c ⟨b, a⟩)⁻¹ : (ZMod d)ˣ) : ZMod d) • u) (e ⟨b, a⟩).1) x := by
        intro u
        rw [hlin u, smul_dotProduct, smul_eq_mul, ← mul_assoc, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mul]
      simp_rw [ang, hdot_cancel]
      let scaleEquiv : (Fin s → ZMod d) ≃ (Fin s → ZMod d) :=
        { toFun := fun u ↦ (((c ⟨b, a⟩)⁻¹ : (ZMod d)ˣ) : ZMod d) • u
          invFun := fun u ↦ (c ⟨b, a⟩ : ZMod d) • u
          left_inv := fun u ↦ by
            dsimp only
            rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
          right_inv := fun u ↦ by
            dsimp only
            rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] }
      exact Equiv.sum_comp scaleEquiv fun u' ↦
        θ' (splitCombine hst_eq u' (e ⟨b, a⟩).1)
          (dotProduct (splitCombine hst_eq u' (e ⟨b, a⟩).1) x)
  choose Cblk hDblk hZblk hTblk using hblock
  -- Concatenate all `B` blocks.
  let Csuff : QuditCircuit d (n + m) := (List.finRange B).flatMap Cblk
  have hDsuff : QuditCircuit.depth Csuff ≤ B * (28 * t ^ 2 + 2 * d ^ s) := by
    have hflat_d : ∀ (L : List (Fin B)),
        QuditCircuit.depth (L.flatMap Cblk) ≤ L.length * (28 * t ^ 2 + 2 * d ^ s) := by
      intro L; induction L with
      | nil => simp
      | cons a l ihl =>
        rw [List.flatMap_cons, QuditCircuit.depth_append, List.length_cons]
        have := hDblk a; have hmul : (l.length + 1) * (28 * t ^ 2 + 2 * d ^ s) =
            l.length * (28 * t ^ 2 + 2 * d ^ s) + (28 * t ^ 2 + 2 * d ^ s) := by ring
        omega
    simpa [Csuff] using hflat_d (List.finRange B)
  have hZsuff : QuditCircuit.size Csuff ≤ B * (28 * t ^ 2) + 2 * L * d ^ s := by
    have hflat_z : ∀ (L : List (Fin B)),
        QuditCircuit.size (L.flatMap Cblk) = (L.map fun b ↦ QuditCircuit.size (Cblk b)).sum := by
      intro L; induction L with
      | nil => simp
      | cons a l ihl =>
        rw [List.flatMap_cons, QuditCircuit.size_append, ihl, List.map_cons, List.sum_cons]
    rw [hflat_z]
    have hto : (List.finRange B).toFinset = Finset.univ := by ext b; simp
    rw [← List.sum_toFinset _ (List.nodup_finRange B), hto]
    have hsum_k : ∑ b : Fin B, k b = L := by
      have hcard := Fintype.card_congr e
      simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe] at hcard
      exact hcard
    calc ∑ b : Fin B, QuditCircuit.size (Cblk b)
        ≤ ∑ b : Fin B, (28 * t ^ 2 + 2 * k b * d ^ s) := Finset.sum_le_sum fun b _ ↦ hZblk b
      _ = B * (28 * t ^ 2) + 2 * (∑ b : Fin B, k b) * d ^ s := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      _ = B * (28 * t ^ 2) + 2 * L * d ^ s := by rw [hsum_k]
  have hTsuff : Tracks Csuff (initWireState d n m) (initWireState d n m)
      (fun x ↦ ∑ w ∈ projReps d t, ∑ u : Fin s → ZMod d,
        θ' (splitCombine hst_eq u w) (dotProduct (splitCombine hst_eq u w) x)) := by
    have hflat_t : ∀ (L : List (Fin B)),
        Tracks (L.flatMap Cblk) (initWireState d n m) (initWireState d n m)
          (fun x ↦ (L.map fun b ↦ ∑ a : Fin (k b), ∑ u : Fin s → ZMod d,
            θ' (splitCombine hst_eq u (e ⟨b, a⟩).1)
              (dotProduct (splitCombine hst_eq u (e ⟨b, a⟩).1) x)).sum) := by
      intro L; induction L with
      | nil => exact tracks_congr (tracks_nil _) rfl (by ext x; simp)
      | cons a l ihl =>
        rw [List.flatMap_cons]
        refine tracks_congr (tracks_append (hTblk a) ihl) rfl ?_
        ext x; simp
    refine tracks_congr (hflat_t (List.finRange B)) rfl ?_
    ext x
    have hto : (List.finRange B).toFinset = Finset.univ := by ext b; simp
    rw [← List.sum_toFinset _ (List.nodup_finRange B), hto, ← Finset.sum_attach (projReps d t)]
    have hsig : ∑ b : Fin B, ∑ a : Fin (k b), ∑ u : Fin s → ZMod d,
          θ' (splitCombine hst_eq u (e ⟨b, a⟩).1)
            (dotProduct (splitCombine hst_eq u (e ⟨b, a⟩).1) x) =
        ∑ p : Σ b : Fin B, Fin (k b), ∑ u : Fin s → ZMod d,
          θ' (splitCombine hst_eq u (e p).1)
            (dotProduct (splitCombine hst_eq u (e p).1) x) :=
      (Fintype.sum_sigma fun p : Σ b : Fin B, Fin (k b) ↦ ∑ u : Fin s → ZMod d,
        θ' (splitCombine hst_eq u (e p).1) (dotProduct (splitCombine hst_eq u (e p).1) x)).symm
    rw [hsig]
    exact Equiv.sum_comp e fun w ↦ ∑ u : Fin s → ZMod d,
      θ' (splitCombine hst_eq u w.1) (dotProduct (splitCombine hst_eq u w.1) x)
  -- Assemble `Cpref ++ Csuff` and verify exact tracking & bounds!
  rcases hpref_circuit with ⟨Cpref, hDpref, hZpref, hTpref⟩
  refine ⟨Cpref ++ Csuff, ?_, ?_, ?_⟩
  · apply tracks_of_implementsDiag
    refine tracks_congr (tracks_append hTpref hTsuff) rfl ?_
    ext x
    simp only [Pi.add_apply]
    -- Partition `projReps d n` into `r < s` and `r ≥ s` (= `splitCombine u w`).
    have hsplit_sum :
        (∑ r : Fin s, ∑ v ∈ projRepsAt d n ⟨r.1, by omega⟩, θ' v (dotProduct v x)) +
        (∑ w ∈ projReps d t, ∑ u : Fin s → ZMod d,
          θ' (splitCombine hst_eq u w) (dotProduct (splitCombine hst_eq u w) x)) =
        ∑ v ∈ projReps d n, θ' v (dotProduct v x) := by
      rw [projReps_eq_biUnion_projRepsAt d n,
        Finset.sum_biUnion (projRepsAt_pairwiseDisjoint d n hd)]
      -- Split `Fin n` into `r.1 < s` and `s ≤ r.1`.
      let S_lo : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ r.1 < s
      let S_hi : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ ¬ r.1 < s
      have hsplit_fin : (∑ r : Fin n, ∑ v ∈ projRepsAt d n r, θ' v (dotProduct v x)) =
          (∑ r ∈ S_lo, ∑ v ∈ projRepsAt d n r, θ' v (dotProduct v x)) +
          (∑ r ∈ S_hi, ∑ v ∈ projRepsAt d n r, θ' v (dotProduct v x)) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n ↦ r.1 < s) _).symm
      rw [hsplit_fin]
      congr 1
      · refine Finset.sum_bij (fun r _ ↦ (⟨r.1, by omega⟩ : Fin n))
          (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
          (fun r₁ _ r₂ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
          (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      · rw [projReps_eq_biUnion_projRepsAt d t,
          Finset.sum_biUnion (projRepsAt_pairwiseDisjoint d t hd)]
        refine Finset.sum_bij (fun (r : Fin t) _ ↦ (⟨s + r.1, by omega⟩ : Fin n))
          (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
          (fun r₁ _ r₂ _ h ↦ Fin.ext (by
            have hv := congr_arg Fin.val h; dsimp only at hv; omega))
          (fun r hr ↦ by
            have hge : ¬ r.1 < s := (Finset.mem_filter.mp hr).2
            exact ⟨⟨r.1 - s, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
          (fun r _ ↦ ?_)
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun (p : (Fin t → ZMod d) × (Fin s → ZMod d)) _ ↦
            splitCombine hst_eq p.2 p.1)
          (fun p hp ↦ ?_)
          (fun p₁ _ p₂ _ h ↦ by
            have hEq := splitCombine_injective hst_eq (a₁ := (p₁.2, p₁.1)) (a₂ := (p₂.2, p₂.1)) h
            exact Prod.ext (congr_arg Prod.snd hEq) (congr_arg Prod.fst hEq))
          (fun v hv ↦ ?_)
          (fun _ _ ↦ rfl)
        · rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
          rw [mem_projRepsAt] at hp1 ⊢
          refine ⟨?_, fun j hj ↦ ?_⟩
          · simp only [splitCombine, show ¬ s + r.1 < s by omega, ↓reduceDIte]
            have hidx : (⟨s + r.1 - s, by omega⟩ : Fin t) = r := Fin.ext (by dsimp only; omega)
            rw [hidx]; exact hp1.1
          · have hgt : s + r.1 < j.1 := hj
            simp only [splitCombine, show ¬ j.1 < s by omega, ↓reduceDIte]
            exact hp1.2 ⟨j.1 - s, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        · rw [mem_projRepsAt] at hv
          let u : Fin s → ZMod d := fun i ↦ v ⟨i.1, by omega⟩
          let w : Fin t → ZMod d := fun i ↦ v ⟨s + i.1, by omega⟩
          refine ⟨(w, u), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
          · rw [mem_projRepsAt]
            exact ⟨hv.1, fun j hj ↦ hv.2 ⟨s + j.1, by omega⟩ (Fin.mk_lt_mk.mpr (by
              have : r.1 < j.1 := hj; omega))⟩
          · ext j; simp only [splitCombine, u, w]
            split_ifs with hjs
            · rfl
            · congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hsplit_sum]
    have h0mem : Pi.single (⟨0, by omega⟩ : Fin n) (1 : ZMod d) ∈ projReps d n := by
      rw [projReps_eq_biUnion_projRepsAt, Finset.mem_biUnion]
      refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [mem_projRepsAt]
      exact ⟨by simp, fun j hj ↦ Pi.single_eq_of_ne (ne_of_gt hj) _⟩
    have hθ'_sum : ∑ v ∈ projReps d n, θ' v (dotProduct v x) =
        φ 0 + ∑ v ∈ projReps d n, θ v (dotProduct v x) := by
      rw [← Finset.add_sum_erase _ _ h0mem,
        ← Finset.add_sum_erase _ (fun v ↦ θ v (dotProduct v x)) h0mem]
      have hrest : ∑ v ∈ (projReps d n).erase (Pi.single ⟨0, by omega⟩ 1), θ' v (dotProduct v x) =
          ∑ v ∈ (projReps d n).erase (Pi.single ⟨0, by omega⟩ 1), θ v (dotProduct v x) :=
        Finset.sum_congr rfl fun v hv ↦ by simp [θ', (Finset.mem_erase.mp hv).1]
      rw [hrest]; simp [θ']; ring
    rw [hθ'_sum, ← hdecomp x]
  · -- Depth bound: `≤ 74000 * (d^(n - 1) / (n + m) + n * max 1 (Nat.clog 2 d))`.
    have ht_sq : t ^ 2 ≤ 4 * d ^ s := calc
      t ^ 2 ≤ (s + 1) ^ 2 := Nat.pow_le_pow_left hts1 2
      _ ≤ 4 * 2 ^ s := sq_add_one_le_four_mul_two_pow s
      _ ≤ 4 * d ^ s := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) s)
    have hL_mul : (d - 1) * L = d ^ t - 1 := mul_projReps_card d t hd
    have hL_le : L ≤ 2 * d ^ (t - 1) := by
      have hpow : d ^ t = d * d ^ (t - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ t), pow_succ']
      have h1 : (d - 1) * L ≤ d * d ^ (t - 1) := by omega
      have h2 : d ≤ 2 * (d - 1) := by omega
      have h3 : (d - 1) * L ≤ (d - 1) * (2 * d ^ (t - 1)) := by
        calc (d - 1) * L ≤ d * d ^ (t - 1) := h1
          _ ≤ (2 * (d - 1)) * d ^ (t - 1) := Nat.mul_le_mul_right _ h2
          _ = (d - 1) * (2 * d ^ (t - 1)) := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    have hL_pos : 1 ≤ L := by
      have hdt : 1 < d ^ t := one_lt_pow₀ hd (by omega)
      have : (d - 1) * L ≠ 0 := by omega
      exact Nat.pos_of_ne_zero (right_ne_zero_of_mul this)
    have hB_pos : 1 ≤ B := by
      change 1 ≤ (L + s - 1) / s
      exact Nat.div_pos (by omega) (by omega)
    have hsB_le : s * B ≤ L + s := by
      have := Nat.mul_div_le (L + s - 1) s
      change s * ((L + s - 1) / s) ≤ L + s
      omega
    have hn_le : n ≤ 8 * d ^ (t - 1) := by
      have h1 := le_four_mul_two_pow_pred t (by omega)
      have h2 : 2 ^ (t - 1) ≤ d ^ (t - 1) := Nat.pow_le_pow_left (by omega) (t - 1)
      omega
    have hpow_add : d ^ (t - 1) * d ^ s = d ^ (n - 1) := by
      rw [← pow_add]; congr 1; omega
    have hsBds_le : s * (B * d ^ s) ≤ 10 * d ^ (n - 1) := by
      calc s * (B * d ^ s) = (s * B) * d ^ s := by ring
        _ ≤ (L + s) * d ^ s := Nat.mul_le_mul_right _ hsB_le
        _ = L * d ^ s + s * d ^ s := by ring
        _ ≤ 2 * d ^ (t - 1) * d ^ s + 8 * d ^ (t - 1) * d ^ s := by
              refine Nat.add_le_add (Nat.mul_le_mul_right _ hL_le) ?_
              have hs_le : s ≤ 8 * d ^ (t - 1) := by omega
              exact Nat.mul_le_mul_right _ hs_le
        _ = 10 * (d ^ (t - 1) * d ^ s) := by ring
        _ = 10 * d ^ (n - 1) := by rw [hpow_add]
    have hnm_le : n + m ≤ 63 * s := by omega
    have hBds_div : B * d ^ s ≤ 630 * (d ^ (n - 1) / (n + m) + 1) := by
      have hmul_le : (n + m) * (B * d ^ s) ≤ 630 * d ^ (n - 1) := by
        calc (n + m) * (B * d ^ s) ≤ (63 * s) * (B * d ^ s) := Nat.mul_le_mul_right _ hnm_le
          _ = 63 * (s * (B * d ^ s)) := by ring
          _ ≤ 63 * (10 * d ^ (n - 1)) := Nat.mul_le_mul_left 63 hsBds_le
          _ = 630 * d ^ (n - 1) := by ring
      have hdm := Nat.div_add_mod (d ^ (n - 1)) (n + m)
      have hmod := Nat.mod_lt (d ^ (n - 1)) (by omega : 0 < n + m)
      have hlt : d ^ (n - 1) < (n + m) * (d ^ (n - 1) / (n + m) + 1) := by
        rw [mul_add, mul_one]; omega
      have hmul_lt : (n + m) * (B * d ^ s) < (n + m) * (630 * (d ^ (n - 1) / (n + m) + 1)) := by
        calc (n + m) * (B * d ^ s) ≤ 630 * d ^ (n - 1) := hmul_le
          _ < 630 * ((n + m) * (d ^ (n - 1) / (n + m) + 1)) :=
                Nat.mul_lt_mul_of_pos_left hlt (by omega)
          _ = (n + m) * (630 * (d ^ (n - 1) / (n + m) + 1)) := by ring
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_lt)
    have hDsuff' : QuditCircuit.depth Csuff ≤ 114 * (B * d ^ s) := by
      calc QuditCircuit.depth Csuff ≤ B * (28 * t ^ 2 + 2 * d ^ s) := hDsuff
        _ ≤ B * (28 * (4 * d ^ s) + 2 * d ^ s) :=
              Nat.mul_le_mul_left B (by omega)
        _ = 114 * (B * d ^ s) := by ring
    have hds_le_Bds : d ^ s ≤ B * d ^ s := Nat.le_mul_of_pos_left _ hB_pos
    have hnlog : 1 ≤ n * max 1 (Nat.clog 2 d) := Nat.mul_pos (by omega) (by omega)
    simp only [QuditCircuit.depth_append]
    omega
  · -- Size bound: `≤ 1130 * d^(n - 1)`.
    have ht_sq : t ^ 2 ≤ 4 * d ^ s := calc
      t ^ 2 ≤ (s + 1) ^ 2 := Nat.pow_le_pow_left hts1 2
      _ ≤ 4 * 2 ^ s := sq_add_one_le_four_mul_two_pow s
      _ ≤ 4 * d ^ s := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) s)
    have hL_mul : (d - 1) * L = d ^ t - 1 := mul_projReps_card d t hd
    have hL_le : L ≤ 2 * d ^ (t - 1) := by
      have hpow : d ^ t = d * d ^ (t - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ t), pow_succ']
      have h2 : d ≤ 2 * (d - 1) := by omega
      have h3 : (d - 1) * L ≤ (d - 1) * (2 * d ^ (t - 1)) := by
        calc (d - 1) * L ≤ d * d ^ (t - 1) := by omega
          _ ≤ (2 * (d - 1)) * d ^ (t - 1) := Nat.mul_le_mul_right _ h2
          _ = (d - 1) * (2 * d ^ (t - 1)) := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    have hsB_le : s * B ≤ L + s := by
      have := Nat.mul_div_le (L + s - 1) s
      change s * ((L + s - 1) / s) ≤ L + s
      omega
    have hn_le : n ≤ 8 * d ^ (t - 1) := by
      have h1 := le_four_mul_two_pow_pred t (by omega)
      have h2 : 2 ^ (t - 1) ≤ d ^ (t - 1) := Nat.pow_le_pow_left (by omega) (t - 1)
      omega
    have hpow_add : d ^ (t - 1) * d ^ s = d ^ (n - 1) := by
      rw [← pow_add]; congr 1; omega
    have hBds_le : B * d ^ s ≤ 10 * d ^ (n - 1) := by
      have h1 : B * d ^ s ≤ s * (B * d ^ s) := Nat.le_mul_of_pos_left _ hs1
      have h2 : s * (B * d ^ s) ≤ 10 * d ^ (n - 1) := by
        calc s * (B * d ^ s) = (s * B) * d ^ s := by ring
          _ ≤ (L + s) * d ^ s := Nat.mul_le_mul_right _ hsB_le
          _ = L * d ^ s + s * d ^ s := by ring
          _ ≤ 2 * d ^ (t - 1) * d ^ s + 8 * d ^ (t - 1) * d ^ s :=
                Nat.add_le_add (Nat.mul_le_mul_right _ hL_le)
                  (Nat.mul_le_mul_right _ (by omega))
          _ = 10 * (d ^ (t - 1) * d ^ s) := by ring
          _ = 10 * d ^ (n - 1) := by rw [hpow_add]
      exact le_trans h1 h2
    have hds_le : d ^ s ≤ d ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hLds_le : L * d ^ s ≤ 2 * d ^ (n - 1) := by
      calc L * d ^ s ≤ 2 * d ^ (t - 1) * d ^ s := Nat.mul_le_mul_right _ hL_le
        _ = 2 * (d ^ (t - 1) * d ^ s) := by ring
        _ = 2 * d ^ (n - 1) := by rw [hpow_add]
    have hBt_le : B * (28 * t ^ 2) ≤ 1120 * d ^ (n - 1) := by
      calc B * (28 * t ^ 2) ≤ B * (28 * (4 * d ^ s)) :=
            Nat.mul_le_mul_left B (Nat.mul_le_mul_left 28 ht_sq)
        _ = 112 * (B * d ^ s) := by ring
        _ ≤ 112 * (10 * d ^ (n - 1)) := Nat.mul_le_mul_left 112 hBds_le
        _ = 1120 * d ^ (n - 1) := by ring
    have h2Lds : 2 * L * d ^ s = 2 * (L * d ^ s) := by ring
    simp only [QuditCircuit.size_append]
    omega

end

end Papers.arxiv_2504_12710
