module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matěj Kuře, Adam Peichl, Jaroslav Bušek,
   Nejat Olgac, Tomáš Vyhlídal, "Non-collocated vibration absorption using delayed resonator for
   spectral and spacial tuning -- analysis and experimental validation", arXiv:2504.01812 (v1),
   https://arxiv.org/abs/2504.01812. Original paper copyright (c) 2024 by the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linearly Chained Mass-Spring-Damper Model with Delayed Position Resonator

Formalizes Section 2 (`sec:main_result:tuning_DR`) and Section 3 setup (`eq:setup-char-matrix`,
`eq:TF`) of `arXiv:2504.01812v1` for an arbitrary `d`-mass linearly chained mechanical structure
coupled to an active delayed-resonator absorber.

## Main declarations

- `MassSpringDamperChain`, `MassSpringDamperChain.IsPhysical`: physical parameter structure and
  strict positivity predicate for a `d`-mass chain with absorber mass, spring, damper, and
  attachment index `absorberPos : Fin d`.
- `absorberVec`, `massVec`, `excitationVec`, `MassSpringDamperChain.controlVec`: canonical input
  and measurement basis vectors on `Fin (d + 1)`.
- `MassSpringDamperChain.massMatrix`, `chainCouplingMatrix`, `MassSpringDamperChain.dampingMatrix`,
  `MassSpringDamperChain.stiffnessMatrix`: mass, damping, and stiffness matrices, together with the
  rank-one sum-of-squares decomposition `chainCouplingMatrix_eq_sum_vecMulVec` and symmetry.
- `MassSpringDamperChain.charMatrix`, `MassSpringDamperChain.targetTransferFun`: closed-loop
  characteristic matrix `R(s; g, τ)` and disturbance-to-target transfer function `P(s; g, τ)`.
- `MassSpringDamperChain.harmonicSteadyState_ode`,
  `MassSpringDamperChain.harmonicSteadyState_target_eq_zero`: time-domain harmonic steady-state
  solution of the delayed differential equation and complete vibration suppression when
  `P(iω; g, τ) = 0`.

## Source correspondence

Corresponds to `modal_main_Automatica.tex`:
- Section 2, Eqs. `\eqref{eq:general:excitation}`,
  `\eqref{eq:systemmodel}`, input vectors `B_f = E_d`, `B_u = E_a - E_p`, and Fig. 1:
  `MassSpringDamperChain`, `massMatrix`,
  `dampingMatrix`, `stiffnessMatrix`, `excitationVec`, `controlVec`.
- Section 3, Eqs. `\eqref{eq:general:cDR_position}`,
  `\eqref{eq:setup-char-matrix}`, `\eqref{eq:TF}`: `charMatrix`, `targetTransferFun`,
  `harmonicSteadyState_ode`, `harmonicSteadyState_target_eq_zero`.

## Formalization Notes

None in this module (Section 3 block-decomposition, Proposition 1, and tuning-formula notes are
tracked in downstream modules and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2504_01812

open Complex Matrix
open scoped BigOperators

/-! ### 1. Chain Parameters and Basis Vectors -/

/-- A linearly chained mechanical structure of `d` primary masses `m_1, ..., m_d` connected by
springs `k_1, ..., k_{d+1}` and dampers `c_1, ..., c_{d+1}` between fixed end frames, together with
an active absorber `(mAbs, kAbs, cAbs)` attached to primary mass `absorberPos`. -/
@[ext]
structure MassSpringDamperChain (d : ℕ) where
  /-- Mass of the active absorber `m_a`. -/
  mAbs : ℝ
  /-- Stiffness of the absorber spring `k_a`. -/
  kAbs : ℝ
  /-- Damping coefficient of the absorber damper `c_a`. -/
  cAbs : ℝ
  /-- Primary chain masses `m_1, ..., m_d`. -/
  mass : Fin d → ℝ
  /-- Chain spring stiffnesses `k_1, ..., k_{d+1}` (`k_1` and `k_{d+1}` connect to the frame). -/
  stiffness : Fin (d + 1) → ℝ
  /-- Chain damper coefficients `c_1, ..., c_{d+1}`. -/
  damping : Fin (d + 1) → ℝ
  /-- Zero-based primary mass index `p` where the absorber is attached (`p.val + 1` in 1-based
  indexing). -/
  absorberPos : Fin d

/-- Positivity of all masses, spring stiffnesses, and damping coefficients of a
`MassSpringDamperChain`. -/
def MassSpringDamperChain.IsPhysical {d : ℕ} (ch : MassSpringDamperChain d) : Prop :=
  0 < ch.mAbs ∧ 0 < ch.kAbs ∧ 0 < ch.cAbs ∧
    (∀ i : Fin d, 0 < ch.mass i) ∧
    (∀ j : Fin (d + 1), 0 < ch.stiffness j) ∧
    (∀ j : Fin (d + 1), 0 < ch.damping j)

theorem MassSpringDamperChain.isPhysical_def {d : ℕ} (ch : MassSpringDamperChain d) :
    ch.IsPhysical = (0 < ch.mAbs ∧ 0 < ch.kAbs ∧ 0 < ch.cAbs ∧
      (∀ i : Fin d, 0 < ch.mass i) ∧
      (∀ j : Fin (d + 1), 0 < ch.stiffness j) ∧
      (∀ j : Fin (d + 1), 0 < ch.damping j)) := rfl

@[simp, grind =]
lemma MassSpringDamperChain.isPhysical_iff {d : ℕ} (ch : MassSpringDamperChain d) :
    ch.IsPhysical ↔ 0 < ch.mAbs ∧ 0 < ch.kAbs ∧ 0 < ch.cAbs ∧
      (∀ i : Fin d, 0 < ch.mass i) ∧
      (∀ j : Fin (d + 1), 0 < ch.stiffness j) ∧
      (∀ j : Fin (d + 1), 0 < ch.damping j) := Iff.rfl

/-- Unit coordinate vector `E_a = [1, 0, ..., 0]ᵀ` selecting the absorber displacement `x_a`. -/
def absorberVec (d : ℕ) : Fin (d + 1) → ℝ :=
  Pi.single 0 1

theorem absorberVec_def (d : ℕ) : absorberVec d = Pi.single 0 1 := rfl

@[simp, grind =]
lemma absorberVec_apply (d : ℕ) (r : Fin (d + 1)) :
    absorberVec d r = if r = 0 then 1 else 0 := by
  simp [absorberVec, Pi.single_apply]

/-- Unit coordinate vector `E_{i+1}` selecting the displacement of primary mass `m_{i+1}`. -/
def massVec {d : ℕ} (i : Fin d) : Fin (d + 1) → ℝ :=
  Pi.single i.succ 1

theorem massVec_def {d : ℕ} (i : Fin d) : massVec i = Pi.single i.succ 1 := rfl

@[simp, grind =]
lemma massVec_apply {d : ℕ} (i : Fin d) (r : Fin (d + 1)) :
    massVec i r = if r = i.succ then 1 else 0 := by
  simp [massVec, Pi.single_apply]

/-- Excitation input vector `B_f = E_d` applying the disturbance force to the last primary mass
`m_d`. -/
def excitationVec (d : ℕ) [NeZero d] : Fin (d + 1) → ℝ :=
  massVec ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩

theorem excitationVec_def (d : ℕ) [NeZero d] :
    excitationVec d = massVec ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ := rfl

@[simp, grind =]
lemma excitationVec_apply (d : ℕ) [NeZero d] (r : Fin (d + 1)) :
    excitationVec d r = if r = Fin.last d then 1 else 0 := by
  have hlast : (⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ : Fin d).succ = Fin.last d := by
    ext; simp [Nat.sub_add_cancel (NeZero.pos d)]
  simp [excitationVec, hlast]

/-- Actuator input vector `B_u = E_a - E_p` acting between the absorber `m_a` and primary mass
`m_{p+1}`. -/
def MassSpringDamperChain.controlVec {d : ℕ} (ch : MassSpringDamperChain d) : Fin (d + 1) → ℝ :=
  absorberVec d - massVec ch.absorberPos

theorem MassSpringDamperChain.controlVec_def {d : ℕ} (ch : MassSpringDamperChain d) :
    ch.controlVec = absorberVec d - massVec ch.absorberPos := rfl

@[simp, grind =]
lemma MassSpringDamperChain.controlVec_apply {d : ℕ} (ch : MassSpringDamperChain d)
    (r : Fin (d + 1)) :
    ch.controlVec r = (if r = 0 then 1 else 0) - (if r = ch.absorberPos.succ then 1 else 0) := by
  simp [MassSpringDamperChain.controlVec]

/-! ### 2. Mass, Stiffness, and Damping Matrices -/

/-- Diagonal mass matrix `M = diag(m_a, m_1, ..., m_d)`. -/
def MassSpringDamperChain.massMatrix {d : ℕ} (ch : MassSpringDamperChain d) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  diagonal (Fin.cons ch.mAbs ch.mass)

theorem MassSpringDamperChain.massMatrix_def {d : ℕ} (ch : MassSpringDamperChain d) :
    ch.massMatrix = diagonal (Fin.cons ch.mAbs ch.mass) := rfl

@[simp, grind =]
lemma MassSpringDamperChain.massMatrix_apply {d : ℕ} (ch : MassSpringDamperChain d)
    (r c : Fin (d + 1)) :
    ch.massMatrix r c =
      if r = c then (Fin.cons ch.mAbs ch.mass : Fin (d + 1) → ℝ) r else 0 := by
  simp [MassSpringDamperChain.massMatrix, diagonal_apply]

/-- Elementary incidence vector for the `j`-th chain coupling element (`j : Fin (d + 1)`):
`j = 0` couples `m_1` to the left frame (`e_1`), `1 ≤ j < d` couples `m_j` and `m_{j+1}`
(`e_j - e_{j+1}`), and `j = d` couples `m_d` to the right frame (`e_d`). -/
def chainElementVec (d : ℕ) (j : Fin (d + 1)) (r : Fin (d + 1)) : ℝ :=
  if (j : ℕ) = 0 then (if (r : ℕ) = 1 then 1 else 0)
  else if (j : ℕ) = d then (if r = Fin.last d then 1 else 0)
  else (if (r : ℕ) = (j : ℕ) then 1 else 0) - (if (r : ℕ) = (j : ℕ) + 1 then 1 else 0)

theorem chainElementVec_def (d : ℕ) (j : Fin (d + 1)) (r : Fin (d + 1)) :
    chainElementVec d j r =
      if (j : ℕ) = 0 then (if (r : ℕ) = 1 then 1 else 0)
      else if (j : ℕ) = d then (if r = Fin.last d then 1 else 0)
      else (if (r : ℕ) = (j : ℕ) then 1 else 0) - (if (r : ℕ) = (j : ℕ) + 1 then 1 else 0) :=
  rfl

/-- Symmetric parallel-interconnection coupling matrix (used identically for stiffness `K` and
damping `C`) for a `d`-mass chain with absorber coupling `wAbs` at `p` and chain couplings
`w : Fin (d + 1) → ℝ`. -/
def chainCouplingMatrix {d : ℕ} (wAbs : ℝ) (w : Fin (d + 1) → ℝ) (p : Fin d) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  of fun r c ↦
    Fin.cases
      (Fin.cases wAbs (fun j ↦ if j = p then -wAbs else 0) c)
      (fun i ↦
        Fin.cases (if i = p then -wAbs else 0)
          (fun j ↦
            if i = j then w i.castSucc + w i.succ + (if i = p then wAbs else 0)
            else if (i : ℕ) + 1 = j then -w j.castSucc
            else if (j : ℕ) + 1 = i then -w i.castSucc
            else 0)
          c)
      r

theorem chainCouplingMatrix_def {d : ℕ} (wAbs : ℝ) (w : Fin (d + 1) → ℝ) (p : Fin d) :
    chainCouplingMatrix wAbs w p = of fun r c ↦
      Fin.cases
        (Fin.cases wAbs (fun j ↦ if j = p then -wAbs else 0) c)
        (fun i ↦
          Fin.cases (if i = p then -wAbs else 0)
            (fun j ↦
              if i = j then w i.castSucc + w i.succ + (if i = p then wAbs else 0)
              else if (i : ℕ) + 1 = j then -w j.castSucc
              else if (j : ℕ) + 1 = i then -w i.castSucc
              else 0)
            c)
        r := rfl

@[simp, grind =]
lemma chainCouplingMatrix_zero_zero {d : ℕ} (wAbs : ℝ) (w : Fin (d + 1) → ℝ) (p : Fin d) :
    chainCouplingMatrix wAbs w p 0 0 = wAbs := rfl

@[simp, grind =]
lemma chainCouplingMatrix_zero_succ {d : ℕ} (wAbs : ℝ) (w : Fin (d + 1) → ℝ) (p j : Fin d) :
    chainCouplingMatrix wAbs w p 0 j.succ = if j = p then -wAbs else 0 := rfl

@[simp, grind =]
lemma chainCouplingMatrix_succ_zero {d : ℕ} (wAbs : ℝ) (w : Fin (d + 1) → ℝ) (p i : Fin d) :
    chainCouplingMatrix wAbs w p i.succ 0 = if i = p then -wAbs else 0 := rfl

@[simp, grind =]
lemma chainCouplingMatrix_succ_succ {d : ℕ} (wAbs : ℝ) (w : Fin (d + 1) → ℝ) (p i j : Fin d) :
    chainCouplingMatrix wAbs w p i.succ j.succ =
      if i = j then w i.castSucc + w i.succ + (if i = p then wAbs else 0)
      else if (i : ℕ) + 1 = j then -w j.castSucc
      else if (j : ℕ) + 1 = i then -w i.castSucc
      else 0 := rfl

theorem chainCouplingMatrix_transpose {d : ℕ} (wAbs : ℝ) (w : Fin (d + 1) → ℝ) (p : Fin d) :
    (chainCouplingMatrix wAbs w p)ᵀ = chainCouplingMatrix wAbs w p := by
  ext r c
  refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c
  · rfl
  · simp
  · simp
  · simp only [transpose_apply, chainCouplingMatrix_succ_succ]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases h1 : (i : ℕ) + 1 = j
      · have h2 : ¬ (j : ℕ) + 1 = i := by omega
        simp [hij, Ne.symm hij, h1, h2]
      · by_cases h2 : (j : ℕ) + 1 = i
        · simp [hij, Ne.symm hij, h1, h2]
        · simp [hij, Ne.symm hij, h1, h2]

private lemma chainElementVec_zero_eval {d : ℕ} [NeZero d] (j : Fin (d + 1)) :
    chainElementVec d j 0 = 0 := by
  have hd : 0 < d := NeZero.pos d
  rw [chainElementVec_def]
  by_cases h0 : (j : ℕ) = 0
  · simp [h0]
  · by_cases hlast : (j : ℕ) = d
    · simp [hlast, Fin.ext_iff, hd.ne]
    · simp [h0, hlast, eq_comm]

private lemma chainElementVec_succ_eval {d : ℕ} [NeZero d] (j : Fin (d + 1)) (i : Fin d) :
    chainElementVec d j i.succ =
      (if (j : ℕ) = (i : ℕ) then (if (j : ℕ) = 0 then 1 else -1) else 0) +
        (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) := by
  rw [chainElementVec_def]
  by_cases h0 : (j : ℕ) = 0
  · simp [h0, eq_comm]
  · by_cases hlast : (j : ℕ) = d
    · have hdnz : d ≠ 0 := fun h ↦ h0 (hlast.trans h)
      have hdi : d ≠ (i : ℕ) := i.isLt.ne'
      have hlast_iff : i.succ = Fin.last d ↔ d = (i : ℕ) + 1 := by
        simp [Fin.ext_iff, eq_comm]
      simp [hlast, hdnz, hdi, hlast_iff]
    · simp only [h0, hlast, ↓reduceIte, Fin.val_succ, Nat.succ.injEq]
      by_cases hji : (j : ℕ) = (i : ℕ) <;> by_cases hji1 : (j : ℕ) = (i : ℕ) + 1
      · omega
      · simp [hji, eq_comm]
      · simp [hji1, eq_comm]
      · simp [hji, hji1, eq_comm]

/-- Rank-one decomposition of `chainCouplingMatrix`: it equals the weighted sum of symmetric outer
products `wAbs • vecMulVec u_a u_a + ∑ j, w j • vecMulVec (chainElementVec d j) ...`. -/
theorem chainCouplingMatrix_eq_sum_vecMulVec {d : ℕ} [NeZero d] (wAbs : ℝ) (w : Fin (d + 1) → ℝ)
    (p : Fin d) :
    chainCouplingMatrix wAbs w p =
      wAbs • vecMulVec (absorberVec d - massVec p) (absorberVec d - massVec p) +
        ∑ j : Fin (d + 1), w j • vecMulVec (chainElementVec d j) (chainElementVec d j) := by
  ext r c
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun k ↦ ?_) c
  · simp [chainElementVec_zero_eval, Fin.succ_ne_zero, eq_comm]
  · simp [chainElementVec_zero_eval, Fin.succ_ne_zero, eq_comm]
    split_ifs <;> ring
  · simp [chainElementVec_zero_eval, Fin.succ_ne_zero, eq_comm]
    split_ifs <;> ring
  · have hsum : (∑ j : Fin (d + 1),
        w j * (chainElementVec d j i.succ * chainElementVec d j k.succ)) =
        if i = k then w i.castSucc + w i.succ
        else if (i : ℕ) + 1 = k then -w k.castSucc
        else if (k : ℕ) + 1 = i then -w i.castSucc
        else 0 := by
      simp only [chainElementVec_succ_eval]
      have hsum_val : ∀ (a : Fin (d + 1)),
          (∑ j : Fin (d + 1), if (j : ℕ) = (a : ℕ) then w j else 0) = w a := by
        intro a
        have hcongr : (∑ j : Fin (d + 1), if (j : ℕ) = (a : ℕ) then w j else 0) =
            ∑ j : Fin (d + 1), if j = a then w j else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.ext_iff]
        rw [hcongr, Finset.sum_ite_eq']
        simp
      have hterm : ∀ j : Fin (d + 1),
          w j * (((if (j : ℕ) = (i : ℕ) then (if (j : ℕ) = 0 then (1 : ℝ) else -1) else 0) +
            (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)) *
            ((if (j : ℕ) = (k : ℕ) then (if (j : ℕ) = 0 then (1 : ℝ) else -1) else 0) +
            (if (j : ℕ) = (k : ℕ) + 1 then 1 else 0))) =
          (if (j : ℕ) = (i : ℕ) ∧ (j : ℕ) = (k : ℕ) then w j else 0) +
          (if (j : ℕ) = (i : ℕ) + 1 ∧ (j : ℕ) = (k : ℕ) + 1 then w j else 0) -
          (if (j : ℕ) = (i : ℕ) + 1 ∧ (j : ℕ) = (k : ℕ) then w j else 0) -
          (if (j : ℕ) = (i : ℕ) ∧ (j : ℕ) = (k : ℕ) + 1 then w j else 0) := by
        intro j
        set α : ℝ := if (j : ℕ) = 0 then 1 else -1
        have hα_sq : α * α = 1 := by
          dsimp only [α]
          split_ifs <;> ring
        have hα_neg : ∀ m : ℕ, (j : ℕ) = m + 1 → α = -1 := by
          intro m hm
          dsimp only [α]
          exact ite_eq_right_iff.mpr fun h0 ↦ absurd (h0 ▸ hm) (Nat.succ_ne_zero m).symm
        by_cases hji : (j : ℕ) = i <;> by_cases hji1 : (j : ℕ) = (i : ℕ) + 1 <;>
          by_cases hjk : (j : ℕ) = k <;> by_cases hjk1 : (j : ℕ) = (k : ℕ) + 1
        all_goals
          try (exfalso; omega)
        all_goals
          first
          | (have h1 := iff_true_intro hji; simp only [h1, ite_true])
          | (have h1 := iff_false_intro hji; simp only [h1, ite_false])
        all_goals
          first
          | (have h2 := iff_true_intro hji1; simp only [h2, ite_true])
          | (have h2 := iff_false_intro hji1; simp only [h2, ite_false])
        all_goals
          first
          | (have h3 := iff_true_intro hjk; simp only [h3, ite_true])
          | (have h3 := iff_false_intro hjk; simp only [h3, ite_false])
        all_goals
          first
          | (have h4 := iff_true_intro hjk1; simp only [h4, ite_true])
          | (have h4 := iff_false_intro hjk1; simp only [h4, ite_false])
        all_goals
          simp only [and_true, and_false, ite_true, ite_false,
            add_zero, zero_add, mul_zero, zero_mul, sub_zero, mul_one, one_mul]
        · rw [hα_sq, mul_one]
        · rw [hα_neg _ hjk1]; ring
        · rw [hα_neg _ hji1]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : (∑ j : Fin (d + 1), if (j : ℕ) = i ∧ (j : ℕ) = k then w j else 0) =
          if i = k then w i.castSucc else 0 := by
        by_cases hik : i = k
        · subst hik
          have hcongr : (∑ j : Fin (d + 1),
              if (j : ℕ) = (i : ℕ) ∧ (j : ℕ) = (i : ℕ) then w j else 0) =
              ∑ j : Fin (d + 1), if (j : ℕ) = (i.castSucc : ℕ) then w j else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by simp [Fin.val_castSucc]
          rw [hcongr, hsum_val i.castSucc, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · have hne : ∀ j : Fin (d + 1), ¬((j : ℕ) = i ∧ (j : ℕ) = k) := fun j ⟨h1, h2⟩ ↦
            hik (Fin.ext (by omega))
          simp [hik, hne]
      have h2 : (∑ j : Fin (d + 1),
          if (j : ℕ) = (i : ℕ) + 1 ∧ (j : ℕ) = (k : ℕ) + 1 then w j else 0) =
          if i = k then w i.succ else 0 := by
        by_cases hik : i = k
        · subst hik
          have hcongr : (∑ j : Fin (d + 1),
              if (j : ℕ) = (i : ℕ) + 1 ∧ (j : ℕ) = (i : ℕ) + 1 then w j else 0) =
              ∑ j : Fin (d + 1), if (j : ℕ) = (i.succ : ℕ) then w j else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by simp [Fin.val_succ]
          rw [hcongr, hsum_val i.succ, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · have hne : ∀ j : Fin (d + 1), ¬((j : ℕ) = (i : ℕ) + 1 ∧ (j : ℕ) = (k : ℕ) + 1) :=
            fun j ⟨h1, h2⟩ ↦ hik (Fin.ext (by omega))
          simp [hik, hne]
      have h3 : (∑ j : Fin (d + 1),
          if (j : ℕ) = (i : ℕ) + 1 ∧ (j : ℕ) = (k : ℕ) then w j else 0) =
          if (i : ℕ) + 1 = k then w k.castSucc else 0 := by
        by_cases hik : (i : ℕ) + 1 = k
        · have hcongr : (∑ j : Fin (d + 1),
              if (j : ℕ) = (i : ℕ) + 1 ∧ (j : ℕ) = k then w j else 0) =
              ∑ j : Fin (d + 1), if (j : ℕ) = (k.castSucc : ℕ) then w j else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by simp [hik]
          rw [hcongr, hsum_val k.castSucc, ite_eq_left_iff.mpr fun h ↦ absurd hik h]
        · have hne : ∀ j : Fin (d + 1), ¬((j : ℕ) = (i : ℕ) + 1 ∧ (j : ℕ) = k) :=
            fun j ⟨h1, h2⟩ ↦ hik (by omega)
          simp [hik, hne]
      have h4 : (∑ j : Fin (d + 1),
          if (j : ℕ) = (i : ℕ) ∧ (j : ℕ) = (k : ℕ) + 1 then w j else 0) =
          if (k : ℕ) + 1 = i then w i.castSucc else 0 := by
        by_cases hki : (k : ℕ) + 1 = i
        · have hcongr : (∑ j : Fin (d + 1),
              if (j : ℕ) = (i : ℕ) ∧ (j : ℕ) = (k : ℕ) + 1 then w j else 0) =
              ∑ j : Fin (d + 1), if (j : ℕ) = (i.castSucc : ℕ) then w j else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by simp [hki]
          rw [hcongr, hsum_val i.castSucc, ite_eq_left_iff.mpr fun h ↦ absurd hki h]
        · have hne : ∀ j : Fin (d + 1), ¬((j : ℕ) = (i : ℕ) ∧ (j : ℕ) = (k : ℕ) + 1) :=
            fun j ⟨h1, h2⟩ ↦ hki (by omega)
          simp [hki, hne]
      rw [h1, h2, h3, h4]
      by_cases hik : i = k
      · subst hik; simp
      · by_cases h12 : (i : ℕ) + 1 = k
        · have h21 : ¬ (k : ℕ) + 1 = i := by omega
          simp [hik, h12, h21]
        · by_cases h21 : (k : ℕ) + 1 = i
          · simp [hik, h12, h21]
          · simp [hik, h12, h21]
    rw [hsum]
    simp only [chainCouplingMatrix_succ_succ]
    by_cases hik : i = k
    · subst hik
      by_cases hip : i = p <;> simp [hip]; ring
    · by_cases hip : i = p <;> by_cases hkp : k = p
      · exfalso; exact hik (hip.trans hkp.symm)
      · subst hip; simp [hik, Ne.symm hik]
      · subst hkp; simp [hik]
      · simp [hik, hip, hkp]

/-- Damping matrix `C` of the mass-spring-damper chain. -/
def MassSpringDamperChain.dampingMatrix {d : ℕ} (ch : MassSpringDamperChain d) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  chainCouplingMatrix ch.cAbs ch.damping ch.absorberPos

theorem MassSpringDamperChain.dampingMatrix_def {d : ℕ} (ch : MassSpringDamperChain d) :
    ch.dampingMatrix = chainCouplingMatrix ch.cAbs ch.damping ch.absorberPos := rfl

/-- Stiffness matrix `K` of the mass-spring-damper chain. -/
def MassSpringDamperChain.stiffnessMatrix {d : ℕ} (ch : MassSpringDamperChain d) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  chainCouplingMatrix ch.kAbs ch.stiffness ch.absorberPos

theorem MassSpringDamperChain.stiffnessMatrix_def {d : ℕ} (ch : MassSpringDamperChain d) :
    ch.stiffnessMatrix = chainCouplingMatrix ch.kAbs ch.stiffness ch.absorberPos := rfl

lemma MassSpringDamperChain.dampingMatrix_transpose {d : ℕ} (ch : MassSpringDamperChain d) :
    ch.dampingMatrixᵀ = ch.dampingMatrix :=
  chainCouplingMatrix_transpose ch.cAbs ch.damping ch.absorberPos

lemma MassSpringDamperChain.stiffnessMatrix_transpose {d : ℕ} (ch : MassSpringDamperChain d) :
    ch.stiffnessMatrixᵀ = ch.stiffnessMatrix :=
  chainCouplingMatrix_transpose ch.kAbs ch.stiffness ch.absorberPos

/-! ### 3. Closed-Loop Characteristic Matrix, Transfer Function, and Harmonic Steady State -/

/-- Closed-loop characteristic matrix `R(s; g, τ) = M s² + C s + K - g B_u E_aᵀ e^{-sτ}`
for delayed position feedback `u(t) = g x_a(t - τ)`. -/
noncomputable def MassSpringDamperChain.charMatrix {d : ℕ} (ch : MassSpringDamperChain d)
    (s : ℂ) (g τ : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  s ^ 2 • ch.massMatrix.map Complex.ofReal +
    s • ch.dampingMatrix.map Complex.ofReal +
    ch.stiffnessMatrix.map Complex.ofReal -
    ((g : ℂ) * Complex.exp (-s * (τ : ℂ))) •
      vecMulVec (Complex.ofReal ∘ ch.controlVec) (Complex.ofReal ∘ absorberVec d)

theorem MassSpringDamperChain.charMatrix_def {d : ℕ} (ch : MassSpringDamperChain d)
    (s : ℂ) (g τ : ℝ) :
    ch.charMatrix s g τ =
      s ^ 2 • ch.massMatrix.map Complex.ofReal +
        s • ch.dampingMatrix.map Complex.ofReal +
        ch.stiffnessMatrix.map Complex.ofReal -
        ((g : ℂ) * Complex.exp (-s * (τ : ℂ))) •
          vecMulVec (Complex.ofReal ∘ ch.controlVec) (Complex.ofReal ∘ absorberVec d) := rfl

@[simp, grind =]
lemma MassSpringDamperChain.charMatrix_apply {d : ℕ} (ch : MassSpringDamperChain d)
    (s : ℂ) (g τ : ℝ) (r c : Fin (d + 1)) :
    ch.charMatrix s g τ r c =
      s ^ 2 * (ch.massMatrix r c : ℂ) + s * (ch.dampingMatrix r c : ℂ) +
        (ch.stiffnessMatrix r c : ℂ) -
        (g : ℂ) * Complex.exp (-s * (τ : ℂ)) * (ch.controlVec r : ℂ) * (absorberVec d c : ℂ) := by
  simp [MassSpringDamperChain.charMatrix, vecMulVec_apply, mul_assoc]

/-- Transfer function `P(s; g, τ) = E_Tᵀ R(s; g, τ)⁻¹ B_f` between the harmonic excitation force
`f` at `m_d` and the displacement `x_n` of the target mass `m_{n+1}`. Note that evaluation away from
the invertible locus `(charMatrix s g τ).det ≠ 0` relies on Lean's matrix nonsingular inverse. -/
noncomputable def MassSpringDamperChain.targetTransferFun {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) (g τ : ℝ) : ℂ :=
  dotProduct (Complex.ofReal ∘ massVec n)
    ((ch.charMatrix s g τ)⁻¹ *ᵥ (Complex.ofReal ∘ excitationVec d))

theorem MassSpringDamperChain.targetTransferFun_def {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) (g τ : ℝ) :
    ch.targetTransferFun n s g τ =
      dotProduct (Complex.ofReal ∘ massVec n)
        ((ch.charMatrix s g τ)⁻¹ *ᵥ (Complex.ofReal ∘ excitationVec d)) := rfl

/-- Complex harmonic displacement amplitude `X = F R(iω; g, τ)⁻¹ B_f` for harmonic excitation
`f(t) = F cos(ωt)`. -/
noncomputable def MassSpringDamperChain.harmonicAmplitude {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (ω F g τ : ℝ) : Fin (d + 1) → ℂ :=
  (ch.charMatrix (I * ω) g τ)⁻¹ *ᵥ ((F : ℂ) • (Complex.ofReal ∘ excitationVec d))

theorem MassSpringDamperChain.harmonicAmplitude_def {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (ω F g τ : ℝ) :
    ch.harmonicAmplitude ω F g τ =
      (ch.charMatrix (I * ω) g τ)⁻¹ *ᵥ ((F : ℂ) • (Complex.ofReal ∘ excitationVec d)) := rfl

/-- Real harmonic steady-state displacement vector `x(t) = Re(X e^{iωt})`. -/
noncomputable def MassSpringDamperChain.harmonicDisplacement {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (ω F g τ t : ℝ) : Fin (d + 1) → ℝ :=
  fun i ↦ (ch.harmonicAmplitude ω F g τ i * Complex.exp (I * ω * t)).re

theorem MassSpringDamperChain.harmonicDisplacement_def {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (ω F g τ t : ℝ) (i : Fin (d + 1)) :
    ch.harmonicDisplacement ω F g τ t i =
      (ch.harmonicAmplitude ω F g τ i * Complex.exp (I * ω * t)).re := rfl

private lemma harmonic_re_eq (z : ℂ) (ω r : ℝ) :
    (z * Complex.exp (I * ω * r)).re = z.re * Real.cos (ω * r) - z.im * Real.sin (ω * r) := by
  have hexp : Complex.exp (I * (ω : ℂ) * (r : ℂ)) =
      ((Real.cos (ω * r) : ℝ) : ℂ) + ((Real.sin (ω * r) : ℝ) : ℂ) * I := by
    rw [show I * (ω : ℂ) * (r : ℂ) = ((ω * r : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma hasDerivAt_harmonic_re (z : ℂ) (ω t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (z * Complex.exp (I * ω * r)).re)
      ((I * ω * z * Complex.exp (I * ω * t)).re) t := by
  have hlin : HasDerivAt (fun r : ℝ ↦ ω * r) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun r : ℝ ↦ z.re * Real.cos (ω * r))
      (z.re * (-Real.sin (ω * t) * ω)) t := (hlin.cos).const_mul z.re
  have hsin : HasDerivAt (fun r : ℝ ↦ z.im * Real.sin (ω * r))
      (z.im * (Real.cos (ω * t) * ω)) t := (hlin.sin).const_mul z.im
  have hsub := hcos.sub hsin
  have hfun : (fun r : ℝ ↦ (z * Complex.exp (I * ω * r)).re) =
      (fun r : ℝ ↦ z.re * Real.cos (ω * r)) - fun r : ℝ ↦ z.im * Real.sin (ω * r) := by
    funext r; exact harmonic_re_eq z ω r
  rw [hfun]
  convert hsub using 1
  rw [show I * (ω : ℂ) * z * Complex.exp (I * ω * t) =
      (I * (ω : ℂ) * z) * Complex.exp (I * ω * t) by ring, harmonic_re_eq]
  simp [Complex.mul_re]
  ring

private lemma hasDerivAt_harmonic_vel_re (z : ℂ) (ω t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (I * ω * z * Complex.exp (I * ω * r)).re)
      (((I * ω) ^ 2 * z * Complex.exp (I * ω * t)).re) t := by
  simpa [mul_assoc, sq] using hasDerivAt_harmonic_re (I * ω * z) ω t

private lemma re_mulVec_ofReal {n : Type*} [Fintype n] (A : Matrix n n ℝ) (v : n → ℂ) :
    A *ᵥ (fun j ↦ (v j).re) = fun i ↦ ((A.map Complex.ofReal *ᵥ v) i).re := by
  ext i
  simp [mulVec, dotProduct, Complex.re_sum]

/-- Time-domain harmonic steady-state solution theorem: whenever `R(iω; g, τ)` is invertible,
`x(t) = Re(X e^{iωt})` with `X = F R(iω; g, τ)⁻¹ B_f` satisfies the closed-loop delayed
differential equation `M x''(t) + C x'(t) + K x(t) = B_f (F cos(ωt)) + B_u (g x_a(t - τ))`
for all `t : ℝ`. -/
theorem MassSpringDamperChain.harmonicSteadyState_ode {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) {ω F g τ : ℝ}
    (hdet : (ch.charMatrix (I * ω) g τ).det ≠ 0) (t : ℝ) :
    let x : ℝ → Fin (d + 1) → ℝ := fun r ↦ ch.harmonicDisplacement ω F g τ r
    let v : ℝ → Fin (d + 1) → ℝ :=
      fun r i ↦ ((I * ω) * ch.harmonicAmplitude ω F g τ i * Complex.exp (I * ω * r)).re
    let a : ℝ → Fin (d + 1) → ℝ :=
      fun r i ↦ ((I * ω) ^ 2 * ch.harmonicAmplitude ω F g τ i * Complex.exp (I * ω * r)).re
    (∀ i, HasDerivAt (fun r : ℝ ↦ x r i) (v t i) t ∧
        HasDerivAt (fun r : ℝ ↦ v r i) (a t i) t) ∧
      ch.massMatrix *ᵥ a t + ch.dampingMatrix *ᵥ v t + ch.stiffnessMatrix *ᵥ x t =
        (F * Real.cos (ω * t)) • excitationVec d + (g * x (t - τ) 0) • ch.controlVec := by
  intro x v a
  refine ⟨fun i ↦ ⟨hasDerivAt_harmonic_re _ ω t, hasDerivAt_harmonic_vel_re _ ω t⟩, ?_⟩
  let X : Fin (d + 1) → ℂ := ch.harmonicAmplitude ω F g τ
  let e : ℂ := Complex.exp (I * ω * t)
  have hunit : IsUnit (ch.charMatrix (I * ω) g τ).det := isUnit_iff_ne_zero.mpr hdet
  have hRX : ch.charMatrix (I * ω) g τ *ᵥ X = (F : ℂ) • (Complex.ofReal ∘ excitationVec d) := by
    simp only [X, harmonicAmplitude, mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, one_mulVec]
  have hRXe : e • (ch.charMatrix (I * ω) g τ *ᵥ X) =
      (e * (F : ℂ)) • (Complex.ofReal ∘ excitationVec d) := by
    rw [hRX, smul_smul]
  have hdelay : Complex.exp (I * ω * ((t - τ : ℝ) : ℂ)) =
      Complex.exp (-(I * ω * (τ : ℂ))) * e := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  ext i
  have hi := congrFun hRXe i
  have hRe := congrArg Complex.re hi
  have hctrl_i : (((ch.charMatrix (I * ω) g τ *ᵥ X) i) * e).re =
      (ch.massMatrix *ᵥ a t + ch.dampingMatrix *ᵥ v t + ch.stiffnessMatrix *ᵥ x t) i -
        (g * x (t - τ) 0) * ch.controlVec i := by
    have hdecomp : ch.charMatrix (I * ω) g τ *ᵥ X =
        (I * ω) ^ 2 • (ch.massMatrix.map Complex.ofReal *ᵥ X) +
        (I * ω) • (ch.dampingMatrix.map Complex.ofReal *ᵥ X) +
        (ch.stiffnessMatrix.map Complex.ofReal *ᵥ X) -
        ((g : ℂ) * Complex.exp (-(I * ω * (τ : ℂ))) * X 0) •
          (Complex.ofReal ∘ ch.controlVec) := by
      ext r
      simp only [charMatrix, sub_mulVec, add_mulVec, smul_mulVec, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have hvec : vecMulVec (Complex.ofReal ∘ ch.controlVec) (Complex.ofReal ∘ absorberVec d) *ᵥ
          X = X 0 • (Complex.ofReal ∘ ch.controlVec) := by
        ext k
        simp only [mulVec, dotProduct, vecMulVec_apply, Function.comp_apply, absorberVec_apply,
          apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, zero_mul,
          one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
          mul_comm]
      rw [hvec]
      simp only [Pi.smul_apply, smul_eq_mul, neg_mul]
      ring
    rw [hdecomp]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      sub_mul, add_mul, Complex.sub_re, Complex.add_re]
    have hM : (ch.massMatrix *ᵥ a t) i =
        (((I * ω) ^ 2 * (ch.massMatrix.map Complex.ofReal *ᵥ X) i) * e).re := by
      rw [re_mulVec_ofReal]
      simp [mulVec, dotProduct, X, e, Complex.re_sum, mul_left_comm, mul_assoc,
        Finset.mul_sum, Finset.sum_mul]
    have hC : (ch.dampingMatrix *ᵥ v t) i =
        (((I * ω) * (ch.dampingMatrix.map Complex.ofReal *ᵥ X) i) * e).re := by
      rw [re_mulVec_ofReal]
      simp [mulVec, dotProduct, X, e, Complex.re_sum, mul_left_comm, mul_assoc,
        Finset.mul_sum, Finset.sum_mul]
    have hK : (ch.stiffnessMatrix *ᵥ x t) i =
        (((ch.stiffnessMatrix.map Complex.ofReal *ᵥ X) i) * e).re := by
      change (ch.stiffnessMatrix *ᵥ (fun j ↦ (X j * e).re)) i = _
      rw [re_mulVec_ofReal]
      simp only [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    have hG : g * x (t - τ) 0 * ch.controlVec i =
        (((g : ℂ) * Complex.exp (-(I * ω * (τ : ℂ))) * X 0 * (ch.controlVec i : ℂ)) * e).re := by
      have hx0 : x (t - τ) 0 = (X 0 * (Complex.exp (-(I * ω * (τ : ℂ))) * e)).re := by
        dsimp only [x]
        rw [harmonicDisplacement_def]
        simp only [X, hdelay]
      rw [hx0]
      have hc : (((g * ch.controlVec i : ℝ) : ℂ) * (X 0 * (Complex.exp (-(I * ω * (τ : ℂ))) *
          e))).re = (g * ch.controlVec i) * (X 0 * (Complex.exp (-(I * ω * (τ : ℂ))) * e)).re := by
        simp [Complex.mul_re]
      calc g * (X 0 * (Complex.exp (-(I * ω * (τ : ℂ))) * e)).re * ch.controlVec i
          = (g * ch.controlVec i) * (X 0 * (Complex.exp (-(I * ω * (τ : ℂ))) * e)).re := by ring
        _ = (((g * ch.controlVec i : ℝ) : ℂ) * (X 0 * (Complex.exp (-(I * ω * (τ : ℂ))) *
            e))).re := hc.symm
        _ = _ := by push_cast; ring_nf
    rw [hM, hC, hK, hG]
  have hRHS : ((e * (F : ℂ)) * (excitationVec d i : ℂ)).re =
      F * Real.cos (ω * t) * excitationVec d i := by
    have he_re : e.re = Real.cos (ω * t) := by
      have he1 : e = ((Real.cos (ω * t) : ℝ) : ℂ) + ((Real.sin (ω * t) : ℝ) : ℂ) * I := by
        dsimp only [e]
        rw [show I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [he1, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    calc ((e * (F : ℂ)) * (excitationVec d i : ℂ)).re
        = (((F * excitationVec d i : ℝ) : ℂ) * e).re := by push_cast; ring_nf
      _ = (F * excitationVec d i) * e.re := by simp [Complex.mul_re]
      _ = F * Real.cos (ω * t) * excitationVec d i := by rw [he_re]; ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hRe ⊢
  change (e * (ch.charMatrix (I * ω) g τ *ᵥ X) i).re =
    ((e * (F : ℂ)) * (excitationVec d i : ℂ)).re at hRe
  rw [show (e * (ch.charMatrix (I * ω) g τ *ᵥ X) i).re =
      (((ch.charMatrix (I * ω) g τ *ᵥ X) i) * e).re by rw [mul_comm]] at hRe
  rw [hctrl_i, hRHS] at hRe
  simp only [Pi.add_apply] at hRe
  linarith

/-- Whenever `targetTransferFun n (I * ω) g τ = 0`, the steady-state harmonic displacement of the
target mass `m_{n+1}` vanishes identically for all `t : ℝ`. -/
theorem MassSpringDamperChain.harmonicSteadyState_target_eq_zero {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (n : Fin d) {ω F g τ : ℝ}
    (hP : ch.targetTransferFun n (I * ω) g τ = 0) (t : ℝ) :
    ch.harmonicDisplacement ω F g τ t n.succ = 0 := by
  have hdot : ∀ v : Fin (d + 1) → ℂ, dotProduct (Complex.ofReal ∘ massVec n) v = v n.succ := by
    intro v
    simp [dotProduct, massVec_apply, apply_ite Complex.ofReal]
  have hX : ch.harmonicAmplitude ω F g τ n.succ =
      (F : ℂ) * ch.targetTransferFun n (I * ω) g τ := by
    rw [harmonicAmplitude_def, mulVec_smul, Pi.smul_apply, smul_eq_mul, targetTransferFun_def, hdot]
  rw [harmonicDisplacement_def, hX, hP, mul_zero, zero_mul, Complex.zero_re]

end Papers.arxiv_2504_01812
