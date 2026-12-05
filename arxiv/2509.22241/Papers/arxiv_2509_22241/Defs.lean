module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Theodorou, Stavros Komineas,
   "Antiferromagnetic domain walls under spin-orbit torque", arXiv:2509.22241 (v2),
   https://arxiv.org/abs/2509.22241. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Discrete and Continuum Antiferromagnetic Spin-Orbit Torque Models

Core definitions, scaling relations, and algebraic identities for Section 2 of
G. Theodorou and S. Komineas, *Antiferromagnetic domain walls under spin-orbit torque*
(`arXiv:2509.22241v2`).

## Main declarations

- `Vec3`, `e1`, `e2`, `e3`, `dot3`, `cross3`: Euclidean `ℝ³` carrier (`Fin 3 → ℝ`) with
  orthonormal basis vectors, inner product (`dot3_eq_dotProduct`), and
  `Mathlib.LinearAlgebra.CrossProduct`.
- `discreteEnergy`, `discreteEffectiveField`, `hasDerivAt_discreteEnergy_single_site`: finite
  antiferromagnetic spin-chain Hamiltonian with exchange `J`,
  Dzyaloshinskii-Moriya coupling `D`, and anisotropy `K`, and its variational gradient.
- `IsDiscreteLLGSOT`, `hasDerivAt_dot3_self_eq_zero_of_isDiscreteLLGSOT`: discrete
  Landau-Lifshitz-Gilbert equation with spin-orbit torque and spin-length
  conservation.
- `epsilonParam`, `scaledTime`, `scaledDM`, `scaledAlpha`, `scaledBeta`, `continuumVelocity`,
  `physicalVelocity`, `physicalPosition`: continuum scaling parameters and algebraic consistency
  identities.
- `continuumEffectiveField`, `IsContinuumSigmaModelSOT`, `tetramerMagnetization`,
  `dimerMagnetization`, `totalMagnetization`: continuum nonlinear `σ`-model PDE for the unit Néel
  vector and tetramer/dimer magnetic moment.

## Source correspondence

- `DWcurrent.tex` (`arXiv:2509.22241v2`), Section 2, Equations `(1)`–`(7)`.

## Formalization notes

- None in Section 2.
-/

public section

namespace Papers.arxiv_2509_22241

open MeasureTheory

/-- Three-dimensional Euclidean vector carrier `ℝ³` represented on `Fin 3 → ℝ`. -/
abbrev Vec3 : Type := Fin 3 → ℝ

/-- First standard unit basis vector `ê₁ = (1, 0, 0)`. -/
@[expose] def e1 : Vec3 := ![1, 0, 0]

/-- Second standard unit basis vector `ê₂ = (0, 1, 0)`. -/
@[expose] def e2 : Vec3 := ![0, 1, 0]

/-- Third standard unit basis vector `ê₃ = (0, 0, 1)`. -/
@[expose] def e3 : Vec3 := ![0, 0, 1]

/-- Euclidean dot product on `Vec3`. -/
@[expose] def dot3 (u v : Vec3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Euclidean cross product on `Vec3` induced by `Mathlib.LinearAlgebra.CrossProduct`. -/
@[expose] def cross3 (u v : Vec3) : Vec3 := crossProduct u v

@[simp] lemma e1_zero : e1 0 = 1 := rfl
@[simp] lemma e1_one : e1 1 = 0 := rfl
@[simp] lemma e1_two : e1 2 = 0 := rfl

@[simp] lemma e2_zero : e2 0 = 0 := rfl
@[simp] lemma e2_one : e2 1 = 1 := rfl
@[simp] lemma e2_two : e2 2 = 0 := rfl

@[simp] lemma e3_zero : e3 0 = 0 := rfl
@[simp] lemma e3_one : e3 1 = 0 := rfl
@[simp] lemma e3_two : e3 2 = 1 := rfl

lemma dot3_def (u v : Vec3) : dot3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := rfl

lemma dot3_eq_dotProduct (u v : Vec3) : dot3 u v = dotProduct u v := by
  simp only [dot3_def, dotProduct, Fin.sum_univ_three]

lemma dot3_comm (u v : Vec3) : dot3 u v = dot3 v u := by
  simp only [dot3_def]; ring

@[simp] lemma dot3_add_left (u v w : Vec3) : dot3 (u + v) w = dot3 u w + dot3 v w := by
  simp only [dot3_def, Pi.add_apply]; ring

@[simp] lemma dot3_add_right (u v w : Vec3) : dot3 u (v + w) = dot3 u v + dot3 u w := by
  simp only [dot3_def, Pi.add_apply]; ring

@[simp] lemma dot3_sub_left (u v w : Vec3) : dot3 (u - v) w = dot3 u w - dot3 v w := by
  simp only [dot3_def, Pi.sub_apply]; ring

@[simp] lemma dot3_sub_right (u v w : Vec3) : dot3 u (v - w) = dot3 u v - dot3 u w := by
  simp only [dot3_def, Pi.sub_apply]; ring

@[simp] lemma dot3_smul_left (c : ℝ) (u v : Vec3) : dot3 (c • u) v = c * dot3 u v := by
  simp only [dot3_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp] lemma dot3_smul_right (c : ℝ) (u v : Vec3) : dot3 u (c • v) = c * dot3 u v := by
  simp only [dot3_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp] lemma cross3_zero_apply (u v : Vec3) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [cross3, crossProduct]

@[simp] lemma cross3_one_apply (u v : Vec3) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [cross3, crossProduct]

@[simp] lemma cross3_two_apply (u v : Vec3) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [cross3, crossProduct]

/-- Extensionality for `Vec3`. -/
theorem vec3_ext {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  funext i; fin_cases i <;> assumption

@[simp] lemma cross3_self (u : Vec3) : cross3 u u = 0 := by
  apply vec3_ext <;> simp <;> ring

@[simp] lemma dot3_cross3_left (u v : Vec3) : dot3 u (cross3 u v) = 0 := by
  simp only [dot3_def, cross3_zero_apply, cross3_one_apply, cross3_two_apply]; ring

@[simp] lemma dot3_cross3_right (u v : Vec3) : dot3 v (cross3 u v) = 0 := by
  simp only [dot3_def, cross3_zero_apply, cross3_one_apply, cross3_two_apply]; ring

/-- Lagrange triple vector product identity `u × (v × w) = (u · w) v - (u · v) w`. -/
theorem cross3_cross3 (u v w : Vec3) :
    cross3 u (cross3 v w) = dot3 u w • v - dot3 u v • w := by
  apply vec3_ext <;> simp [dot3_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Lagrange norm identity `|u × v|² + (u · v)² = |u|² |v|²`. -/
theorem dot3_cross3_self_add_sq (u v : Vec3) :
    dot3 (cross3 u v) (cross3 u v) + dot3 u v ^ 2 = dot3 u u * dot3 v v := by
  simp only [dot3_def, cross3_zero_apply, cross3_one_apply, cross3_two_apply]; ring

/-- For a unit vector `n` (`n · n = 1`), `n × w = 0` holds if and only if `w` is parallel to `n`. -/
theorem cross3_eq_zero_iff_of_unit {n : Vec3} (hn : dot3 n n = 1) (w : Vec3) :
    cross3 n w = 0 ↔ w = dot3 n w • n := by
  constructor
  · intro h
    have h0 : cross3 n 0 = 0 := by apply vec3_ext <;> simp
    have h1 : cross3 n (cross3 n w) = 0 := by rw [h, h0]
    rw [cross3_cross3, hn, one_smul, sub_eq_zero] at h1
    exact h1.symm
  · intro h
    rw [h]
    apply vec3_ext <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

/-! ### Discrete spin-chain Hamiltonian and LLG-SOT dynamics (Section 2, Eqs. (1)–(2)) -/

/-- Magnetic energy `E^d` of an `(N + 1)`-site spin chain with antiferromagnetic exchange `J`,
Dzyaloshinskii-Moriya coupling `D` along `ê₂`, and perpendicular anisotropy `K`. -/
noncomputable def discreteEnergy (J D K s : ℝ) (N : ℕ) (S : Fin (N + 1) → Vec3) : ℝ :=
  (∑ i : Fin N, (J * dot3 (S i.castSucc) (S i.succ) +
      D * dot3 e2 (cross3 (S i.castSucc) (S i.succ)))) +
    ∑ i : Fin (N + 1), (K / 2) * (s ^ 2 - S i 2 ^ 2)

/-- Effective magnetic field `F_i = -∂E^d/∂S_i` at an interior site `i` (`0 < i < N`) of the
discrete spin chain. -/
def discreteEffectiveField (J D K : ℝ) {N : ℕ} (S : Fin (N + 1) → Vec3) (i : Fin (N + 1))
    (h0 : 0 < i.1) (hN : i.1 < N) : Vec3 :=
  let im : Fin (N + 1) := ⟨i.1 - 1, by omega⟩
  let ip : Fin (N + 1) := ⟨i.1 + 1, by omega⟩
  (-J) • (S im + S ip) + D • cross3 e2 (S ip - S im) + (K * S i 2) • e3

lemma discreteEnergy_def (J D K s : ℝ) (N : ℕ) (S : Fin (N + 1) → Vec3) :
    discreteEnergy J D K s N S =
      (∑ i : Fin N, (J * dot3 (S i.castSucc) (S i.succ) +
          D * dot3 e2 (cross3 (S i.castSucc) (S i.succ)))) +
        ∑ i : Fin (N + 1), (K / 2) * (s ^ 2 - S i 2 ^ 2) := by
  rw [discreteEnergy]

lemma discreteEffectiveField_def (J D K : ℝ) {N : ℕ} (S : Fin (N + 1) → Vec3) (i : Fin (N + 1))
    (h0 : 0 < i.1) (hN : i.1 < N) :
    discreteEffectiveField J D K S i h0 hN =
      (-J) • (S ⟨i.1 - 1, by omega⟩ + S ⟨i.1 + 1, by omega⟩) +
        D • cross3 e2 (S ⟨i.1 + 1, by omega⟩ - S ⟨i.1 - 1, by omega⟩) + (K * S i 2) • e3 := by
  rw [discreteEffectiveField]

/-- Without DM coupling (`D = 0`), `discreteEffectiveField` matches Eq. `(2)` (`DWcurrent.tex:162`):
`F_i = -J (S_{i-1} + S_{i+1}) + K (S_i)_3 ê₃`. -/
lemma discreteEffectiveField_zero_DM (J K : ℝ) {N : ℕ} (S : Fin (N + 1) → Vec3) (i : Fin (N + 1))
    (h0 : 0 < i.1) (hN : i.1 < N) :
    discreteEffectiveField J 0 K S i h0 hN =
      (-J) • (S ⟨i.1 - 1, by omega⟩ + S ⟨i.1 + 1, by omega⟩) + (K * S i 2) • e3 := by
  simp [discreteEffectiveField_def]

/-- Directional variational derivative of `discreteEnergy` along an interior perturbation at site
`i` (`0 < i < N`) equals `-dot3 (discreteEffectiveField ...) δS`. -/
theorem hasDerivAt_discreteEnergy_single_site (J D K s : ℝ) {N : ℕ}
    (S : Fin (N + 1) → Vec3) (i : Fin (N + 1)) (h0 : 0 < i.1) (hN : i.1 < N) (δS : Vec3) :
    HasDerivAt
      (fun ε : ℝ ↦ discreteEnergy J D K s N (Function.update S i (S i + ε • δS)))
      (-dot3 (discreteEffectiveField J D K S i h0 hN) δS) 0 := by
  let im : Fin (N + 1) := ⟨i.1 - 1, by omega⟩
  let ip : Fin (N + 1) := ⟨i.1 + 1, by omega⟩
  let b_prev : Fin N := ⟨i.1 - 1, by omega⟩
  let b_next : Fin N := ⟨i.1, hN⟩
  have hb_prev_cast : b_prev.castSucc = im := by ext; simp [b_prev, im]
  have hb_prev_succ : b_prev.succ = i := by
    ext; simp only [Fin.val_succ, b_prev]; omega
  have hb_next_cast : b_next.castSucc = i := by ext; simp [b_next]
  have hb_next_succ : b_next.succ = ip := by ext; simp [b_next, ip]
  have him_ne : im ≠ i := by intro h; have := congrArg Fin.val h; simp [im] at this; omega
  have hip_ne : ip ≠ i := by intro h; have := congrArg Fin.val h; simp [ip] at this
  have hb_ne : b_prev ≠ b_next := by
    intro h; have := congrArg Fin.val h; simp [b_prev, b_next] at this; omega
  have h_energy_expand : ∀ ε : ℝ,
      discreteEnergy J D K s N (Function.update S i (S i + ε • δS)) =
        discreteEnergy J D K s N S +
          ε * (-dot3 (discreteEffectiveField J D K S i h0 hN) δS) +
          ε ^ 2 * (-(K / 2) * δS 2 ^ 2) := by
    intro ε
    have hbond :
        (∑ j : Fin N,
          (J * dot3 (Function.update S i (S i + ε • δS) j.castSucc)
              (Function.update S i (S i + ε • δS) j.succ) +
            D * dot3 e2 (cross3 (Function.update S i (S i + ε • δS) j.castSucc)
              (Function.update S i (S i + ε • δS) j.succ)))) -
        (∑ j : Fin N,
          (J * dot3 (S j.castSucc) (S j.succ) +
            D * dot3 e2 (cross3 (S j.castSucc) (S j.succ)))) =
          ε * (J * (dot3 (S im) δS + dot3 δS (S ip)) +
            D * (dot3 e2 (cross3 (S im) δS) + dot3 e2 (cross3 δS (S ip)))) := by
      rw [← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b_prev)]
      rw [← Finset.add_sum_erase (Finset.univ.erase b_prev) _
        (Finset.mem_erase.mpr ⟨hb_ne.symm, Finset.mem_univ b_next⟩)]
      have hrest :
          ∑ x ∈ (Finset.univ.erase b_prev).erase b_next,
            ((J * dot3 (Function.update S i (S i + ε • δS) x.castSucc)
                (Function.update S i (S i + ε • δS) x.succ) +
              D * dot3 e2 (cross3 (Function.update S i (S i + ε • δS) x.castSucc)
                (Function.update S i (S i + ε • δS) x.succ))) -
            (J * dot3 (S x.castSucc) (S x.succ) +
              D * dot3 e2 (cross3 (S x.castSucc) (S x.succ)))) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_erase] at hx
        have hxc : x.castSucc ≠ i := by
          intro h
          have hval : x.1 = i.1 := congrArg Fin.val h
          apply hx.1; exact Fin.ext (by change x.1 = i.1; exact hval)
        have hxs : x.succ ≠ i := by
          intro h
          have hval : x.1 + 1 = i.1 := congrArg Fin.val h
          apply hx.2.1; exact Fin.ext (by change x.1 = i.1 - 1; omega)
        simp [Function.update_of_ne hxc, Function.update_of_ne hxs]
      rw [hrest, add_zero, hb_prev_cast, hb_prev_succ, hb_next_cast, hb_next_succ]
      simp only [Function.update_self, Function.update_of_ne him_ne, Function.update_of_ne hip_ne,
        dot3_def, cross3_zero_apply, cross3_one_apply, cross3_two_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, e2_zero, e2_one, e2_two]
      ring
    have hanis :
        (∑ j : Fin (N + 1), (K / 2) * (s ^ 2 - Function.update S i (S i + ε • δS) j 2 ^ 2)) -
        (∑ j : Fin (N + 1), (K / 2) * (s ^ 2 - S j 2 ^ 2)) =
          ε * (-K * S i 2 * δS 2) + ε ^ 2 * (-(K / 2) * δS 2 ^ 2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest :
          ∑ x ∈ Finset.univ.erase i,
            ((K / 2) * (s ^ 2 - Function.update S i (S i + ε • δS) x 2 ^ 2) -
             (K / 2) * (s ^ 2 - S x 2 ^ 2)) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_erase] at hx
        simp [Function.update_of_ne hx.1]
      rw [hrest, add_zero]
      simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hcoeff :
        J * (dot3 (S im) δS + dot3 δS (S ip)) +
          D * (dot3 e2 (cross3 (S im) δS) + dot3 e2 (cross3 δS (S ip))) + (-K * S i 2 * δS 2) =
        -dot3 (discreteEffectiveField J D K S i h0 hN) δS := by
      dsimp only [discreteEffectiveField, im, ip]
      simp only [dot3_def, cross3_zero_apply, cross3_one_apply, cross3_two_apply,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        e2_zero, e2_one, e2_two, e3_zero, e3_one, e3_two]
      ring
    have hsplit :
        discreteEnergy J D K s N (Function.update S i (S i + ε • δS)) -
          discreteEnergy J D K s N S =
        ((∑ j : Fin N,
          (J * dot3 (Function.update S i (S i + ε • δS) j.castSucc)
              (Function.update S i (S i + ε • δS) j.succ) +
            D * dot3 e2 (cross3 (Function.update S i (S i + ε • δS) j.castSucc)
              (Function.update S i (S i + ε • δS) j.succ)))) -
        (∑ j : Fin N,
          (J * dot3 (S j.castSucc) (S j.succ) +
            D * dot3 e2 (cross3 (S j.castSucc) (S j.succ))))) +
        ((∑ j : Fin (N + 1), (K / 2) * (s ^ 2 - Function.update S i (S i + ε • δS) j 2 ^ 2)) -
        (∑ j : Fin (N + 1), (K / 2) * (s ^ 2 - S j 2 ^ 2))) := by
      simp only [discreteEnergy]; ring
    rw [hbond, hanis] at hsplit
    calc
      discreteEnergy J D K s N (Function.update S i (S i + ε • δS))
        = (discreteEnergy J D K s N (Function.update S i (S i + ε • δS)) -
            discreteEnergy J D K s N S) + discreteEnergy J D K s N S := by ring
      _ = discreteEnergy J D K s N S +
            ε * (J * (dot3 (S im) δS + dot3 δS (S ip)) +
              D * (dot3 e2 (cross3 (S im) δS) + dot3 e2 (cross3 δS (S ip))) +
              (-K * S i 2 * δS 2)) +
            ε ^ 2 * (-(K / 2) * δS 2 ^ 2) := by rw [hsplit]; ring
      _ = discreteEnergy J D K s N S +
            ε * (-dot3 (discreteEffectiveField J D K S i h0 hN) δS) +
            ε ^ 2 * (-(K / 2) * δS 2 ^ 2) := by rw [hcoeff]
  have hd : HasDerivAt
      (fun ε : ℝ ↦ discreteEnergy J D K s N S +
        ε * (-dot3 (discreteEffectiveField J D K S i h0 hN) δS) +
        ε ^ 2 * (-(K / 2) * δS 2 ^ 2))
      (-dot3 (discreteEffectiveField J D K S i h0 hN) δS) 0 := by
    let c := -dot3 (discreteEffectiveField J D K S i h0 hN) δS
    let q := -(K / 2) * δS 2 ^ 2
    have h1 : HasDerivAt (fun ε : ℝ ↦ discreteEnergy J D K s N S + ε * c) (1 * c) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (discreteEnergy J D K s N S)
    have hsq : HasDerivAt (fun ε : ℝ ↦ ε ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
      hasDerivAt_pow 2 (0 : ℝ)
    have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * q) (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * q) 0 :=
      hsq.mul_const q
    have h12 : HasDerivAt
        (fun ε : ℝ ↦ discreteEnergy J D K s N S + ε * c + ε ^ 2 * q)
        (1 * c + ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * q) 0 :=
      h1.add h2
    have hd_val : 1 * c + ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * q = c := by norm_num
    change HasDerivAt (fun ε : ℝ ↦ discreteEnergy J D K s N S + ε * c + ε ^ 2 * q) c 0
    convert h12 using 2
    exact hd_val.symm
  have heq :
      (fun ε : ℝ ↦ discreteEnergy J D K s N S +
        ε * (-dot3 (discreteEffectiveField J D K S i h0 hN) δS) +
        ε ^ 2 * (-(K / 2) * δS 2 ^ 2)) =
      (fun ε : ℝ ↦ discreteEnergy J D K s N (Function.update S i (S i + ε • δS))) :=
    funext fun ε ↦ (h_energy_expand ε).symm
  exact heq ▸ hd

/-- Discrete Landau-Lifshitz-Gilbert equation with spin-orbit torque
for a site trajectory `S : ℝ → Vec3`, effective field `F : ℝ → Vec3`, damping `α̃`, torque
amplitude `β̃`, and spin polarization `p̂`: `∂S/∂t = S × (F - α̃ ∂S/∂t - β̃ S × p̂)`. -/
def IsDiscreteLLGSOT (αt βt : ℝ) (phat : Vec3) (S F : ℝ → Vec3) (t : ℝ) : Prop :=
  ∃ dS : Vec3, HasDerivAt S dS t ∧
    dS = cross3 (S t) (F t - αt • dS - βt • cross3 (S t) phat)

/-- Any trajectory satisfying `IsDiscreteLLGSOT` conserves spin length `S(t) · S(t)` at time `t`. -/
theorem hasDerivAt_dot3_self_eq_zero_of_isDiscreteLLGSOT {αt βt : ℝ} {phat : Vec3}
    {S F : ℝ → Vec3} {t : ℝ} (h : IsDiscreteLLGSOT αt βt phat S F t) :
    HasDerivAt (fun τ ↦ dot3 (S τ) (S τ)) 0 t := by
  rcases h with ⟨dS, hdS, heq⟩
  have hcoord : ∀ k : Fin 3, HasDerivAt (fun τ ↦ S τ k) (dS k) t := fun k ↦ by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt (x := S t)
    exact hp.comp_hasDerivAt t hdS
  have h_prod : HasDerivAt (fun τ ↦ S τ 0 * S τ 0 + S τ 1 * S τ 1 + S τ 2 * S τ 2)
      ((dS 0 * S t 0 + S t 0 * dS 0) + (dS 1 * S t 1 + S t 1 * dS 1) +
        (dS 2 * S t 2 + S t 2 * dS 2)) t :=
    ((hcoord 0).mul (hcoord 0)).add ((hcoord 1).mul (hcoord 1)) |>.add ((hcoord 2).mul (hcoord 2))
  have h_orth : (dS 0 * S t 0 + S t 0 * dS 0) + (dS 1 * S t 1 + S t 1 * dS 1) +
      (dS 2 * S t 2 + S t 2 * dS 2) = 0 := by
    have hdot : dot3 (S t) dS = 0 := by
      rw [heq]; exact dot3_cross3_left (S t) _
    simp only [dot3_def] at hdot
    linarith
  rw [h_orth] at h_prod
  simpa [dot3_def] using h_prod

/-- Microscopic spin-torque parameter `β̃ = J_e A b / (e s²)` in terms of current density `J_e`,
single-spin area `A`, electron charge `e`, polarization constant `b`, and spin length `s`
(Section 2). -/
noncomputable def discreteSpinTorqueParam (Je A b e s : ℝ) : ℝ := (Je * A * b) / (e * s ^ 2)

lemma discreteSpinTorqueParam_def (Je A b e s : ℝ) :
    discreteSpinTorqueParam Je A b e s = (Je * A * b) / (e * s ^ 2) := by
  rw [discreteSpinTorqueParam]

lemma isDiscreteLLGSOT_iff (αt βt : ℝ) (phat : Vec3) (S F : ℝ → Vec3) (t : ℝ) :
    IsDiscreteLLGSOT αt βt phat S F t ↔
      ∃ dS : Vec3, HasDerivAt S dS t ∧
        dS = cross3 (S t) (F t - αt • dS - βt • cross3 (S t) phat) := by
  rw [IsDiscreteLLGSOT]

/-! ### Continuum scaling and nonlinear σ-model PDE (Section 2, Eqs. (3)–(7)) -/

/-- Small anisotropy-to-exchange ratio `ε = √(K / J)`. -/
noncomputable def epsilonParam (K J : ℝ) : ℝ := Real.sqrt (K / J)

/-- Dimensionless continuum time `τ = 2√2 ε s J t`. -/
noncomputable def scaledTime (ε s J t : ℝ) : ℝ := 2 * Real.sqrt 2 * ε * s * J * t

/-- Dimensionless Dzyaloshinskii-Moriya parameter `λ = D / (ε J)`. -/
noncomputable def scaledDM (D ε J : ℝ) : ℝ := D / (ε * J)

/-- Dimensionless Gilbert damping parameter `α = (2√2 / ε) s α̃`. -/
noncomputable def scaledAlpha (ε s αt : ℝ) : ℝ := (2 * Real.sqrt 2 / ε) * s * αt

/-- Dimensionless spin-orbit torque parameter `β = β̃ / (ε² J)`. -/
noncomputable def scaledBeta (ε J βt : ℝ) : ℝ := βt / (ε ^ 2 * J)

/-- Continuum velocity `v = v_s / (2√2 a s J)` from lattice velocity `v_s` (Section 2). -/
noncomputable def continuumVelocity (vs a s J : ℝ) : ℝ := vs / (2 * Real.sqrt 2 * a * s * J)

/-- Physical domain-wall velocity `v_ph = 2√2 a s J v` (Section 3.1, Fig. 3). -/
noncomputable def physicalVelocity (a s J v : ℝ) : ℝ := 2 * Real.sqrt 2 * a * s * J * v

lemma epsilonParam_def (K J : ℝ) : epsilonParam K J = Real.sqrt (K / J) := by
  rw [epsilonParam]

lemma scaledTime_def (ε s J t : ℝ) : scaledTime ε s J t = 2 * Real.sqrt 2 * ε * s * J * t := by
  rw [scaledTime]

lemma scaledDM_def (D ε J : ℝ) : scaledDM D ε J = D / (ε * J) := by
  rw [scaledDM]

lemma scaledDM_epsilonParam {D K J : ℝ} (hK : 0 ≤ K) (hJ : 0 < J) :
    scaledDM D (epsilonParam K J) J = D / Real.sqrt (K * J) := by
  simp only [scaledDM, epsilonParam]
  have hsqrt : Real.sqrt (K / J) * J = Real.sqrt (K * J) := by
    rw [Real.sqrt_div hK, div_mul_eq_mul_div]
    have hJne : Real.sqrt J ≠ 0 := (Real.sqrt_pos.mpr hJ).ne'
    rw [div_eq_iff hJne, Real.sqrt_mul hK, mul_assoc, Real.mul_self_sqrt hJ.le]
  rw [hsqrt]

lemma scaledAlpha_def (ε s αt : ℝ) : scaledAlpha ε s αt = (2 * Real.sqrt 2 / ε) * s * αt := by
  rw [scaledAlpha]

lemma scaledBeta_def (ε J βt : ℝ) : scaledBeta ε J βt = βt / (ε ^ 2 * J) := by
  rw [scaledBeta]

lemma continuumVelocity_def (vs a s J : ℝ) :
    continuumVelocity vs a s J = vs / (2 * Real.sqrt 2 * a * s * J) := by
  rw [continuumVelocity]

lemma physicalVelocity_def (a s J v : ℝ) :
    physicalVelocity a s J v = 2 * Real.sqrt 2 * a * s * J * v := by
  rw [physicalVelocity]

/-- Physical position `x_ph = a x / ε` (Section 2, line 185). -/
noncomputable def physicalPosition (a ε x : ℝ) : ℝ := a * x / ε

lemma physicalPosition_def (a ε x : ℝ) : physicalPosition a ε x = a * x / ε := by
  rw [physicalPosition]

lemma physicalPosition_mul_epsilon {a ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    physicalPosition a ε x * ε = a * x := by
  rw [physicalPosition_def]
  exact div_mul_cancel₀ (a * x) hε

lemma epsilonParam_sq {K J : ℝ} (hK : 0 ≤ K) (hJ : 0 < J) :
    epsilonParam K J ^ 2 = K / J :=
  Real.sq_sqrt (div_nonneg hK hJ.le)

lemma scaledDM_mul_epsilon_mul_J {D K J : ℝ} (hK : 0 < K) (hJ : 0 < J) :
    scaledDM D (epsilonParam K J) J * epsilonParam K J * J = D := by
  rw [scaledDM_epsilonParam hK.le hJ]
  have hsqrt : Real.sqrt (K / J) * J = Real.sqrt (K * J) := by
    rw [Real.sqrt_div hK.le, div_mul_eq_mul_div]
    have hJne : Real.sqrt J ≠ 0 := (Real.sqrt_pos.mpr hJ).ne'
    rw [div_eq_iff hJne, Real.sqrt_mul hK.le, mul_assoc, Real.mul_self_sqrt hJ.le]
  have hKJne : Real.sqrt (K * J) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hK hJ)).ne'
  calc
    D / Real.sqrt (K * J) * Real.sqrt (K / J) * J
      = D / Real.sqrt (K * J) * (Real.sqrt (K / J) * J) := by ring
    _ = D / Real.sqrt (K * J) * Real.sqrt (K * J) := by rw [hsqrt]
    _ = D := div_mul_cancel₀ D hKJne

lemma scaledBeta_mul_epsilon_sq_mul_J {K J βt : ℝ} (hK : 0 < K) (hJ : 0 < J) :
    scaledBeta (epsilonParam K J) J βt * epsilonParam K J ^ 2 * J = βt := by
  simp only [scaledBeta]
  rw [epsilonParam_sq hK.le hJ]
  have hKne : K ≠ 0 := hK.ne'
  have hJne : J ≠ 0 := hJ.ne'
  field_simp [hKne, hJne]

lemma physicalVelocity_continuumVelocity {vs a s J : ℝ}
    (ha : a ≠ 0) (hs : s ≠ 0) (hJ : J ≠ 0) :
    physicalVelocity a s J (continuumVelocity vs a s J) = vs := by
  simp only [physicalVelocity, continuumVelocity]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [h2, ha, hs, hJ]

/-- Continuum effective field `f = n'' - 2λ (ê₂ × n') + n₃ ê₃`. -/
def continuumEffectiveField (lam : ℝ) (n n_x n_xx : Vec3) : Vec3 :=
  n_xx - (2 * lam) • cross3 e2 n_x + (n 2) • e3

lemma continuumEffectiveField_def (lam : ℝ) (n n_x n_xx : Vec3) :
    continuumEffectiveField lam n n_x n_xx =
      n_xx - (2 * lam) • cross3 e2 n_x + (n 2) • e3 := by
  rw [continuumEffectiveField]

/-- Continuum damped spin-orbit-torque nonlinear `σ`-model equation
`n × (n̈ - f + β (n × p̂) + α ṅ) = 0`. -/
def IsContinuumSigmaModelSOT (lam α β : ℝ) (phat : Vec3)
    (n n_t n_tt n_x n_xx : Vec3) : Prop :=
  cross3 n (n_tt - continuumEffectiveField lam n n_x n_xx +
    β • cross3 n phat + α • n_t) = 0

lemma isContinuumSigmaModelSOT_iff (lam α β : ℝ) (phat : Vec3)
    (n n_t n_tt n_x n_xx : Vec3) :
    IsContinuumSigmaModelSOT lam α β phat n n_t n_tt n_x n_xx ↔
      cross3 n (n_tt - continuumEffectiveField lam n n_x n_xx +
        β • cross3 n phat + α • n_t) = 0 := by
  rw [IsContinuumSigmaModelSOT]

/-- Tetramer magnetization density `m = (ε / (2√2)) (n × ṅ)`. -/
noncomputable def tetramerMagnetization (ε : ℝ) (n n_t : Vec3) : Vec3 :=
  (ε / (2 * Real.sqrt 2)) • cross3 n n_t

lemma tetramerMagnetization_def (ε : ℝ) (n n_t : Vec3) :
    tetramerMagnetization ε n n_t = (ε / (2 * Real.sqrt 2)) • cross3 n n_t := by
  rw [tetramerMagnetization]

/-- Dimer-chain magnetization density `m = (ε / (2√2)) (n × ṅ) + (ε / 2) n'`
for strictly one-dimensional superlattice antiferromagnets (Section 2, line 208). -/
noncomputable def dimerMagnetization (ε : ℝ) (n n_t n_x : Vec3) : Vec3 :=
  tetramerMagnetization ε n n_t + (ε / 2) • n_x

lemma dimerMagnetization_def (ε : ℝ) (n n_t n_x : Vec3) :
    dimerMagnetization ε n n_t n_x = tetramerMagnetization ε n n_t + (ε / 2) • n_x := by
  rw [dimerMagnetization]

/-- Physical spin per tetramer site `μ = 4 s m` (Section 2). -/
noncomputable def tetramerPhysicalSpin (s : ℝ) (m : Vec3) : Vec3 := (4 * s) • m

lemma tetramerPhysicalSpin_def (s : ℝ) (m : Vec3) :
    tetramerPhysicalSpin s m = (4 * s) • m := by
  rw [tetramerPhysicalSpin]

/-- Total magnetic moment `ℳ = (s / √2) ∫_{-∞}^∞ (n × ṅ) dx`. -/
noncomputable def totalMagnetization (s : ℝ) (n n_t : ℝ → Vec3) : Vec3 :=
  fun i ↦ (s / Real.sqrt 2) * ∫ x : ℝ, cross3 (n x) (n_t x) i

lemma totalMagnetization_def (s : ℝ) (n n_t : ℝ → Vec3) :
    totalMagnetization s n n_t =
      fun i ↦ (s / Real.sqrt 2) * ∫ x : ℝ, cross3 (n x) (n_t x) i := by
  funext i; rw [totalMagnetization]

@[simp] lemma totalMagnetization_apply (s : ℝ) (n n_t : ℝ → Vec3) (i : Fin 3) :
    totalMagnetization s n n_t i = (s / Real.sqrt 2) * ∫ x : ℝ, cross3 (n x) (n_t x) i := by
  rw [totalMagnetization]

/-- Equivalence between the spatial integral of `(4s / (2ε)) m` and `totalMagnetization`. -/
theorem totalMagnetization_eq_scaled_integral_tetramer {s ε : ℝ} (hε : ε ≠ 0)
    (n n_t : ℝ → Vec3) (i : Fin 3) :
    ((4 * s) / (2 * ε)) * ∫ x : ℝ, tetramerMagnetization ε (n x) (n_t x) i =
      totalMagnetization s n n_t i := by
  simp only [tetramerMagnetization, totalMagnetization, Pi.smul_apply, smul_eq_mul,
    MeasureTheory.integral_const_mul]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hε, h2]
  ring

end Papers.arxiv_2509_22241
