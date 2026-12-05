module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atanu Manna, Suvra Kanti Chakraborty,
   "Extending Hridaya Kolam to Multiple Loops: A Study of Non-Coprime Dot--Arm Structures",
   arXiv:2510.18907 (v1), https://arxiv.org/abs/2510.18907v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18907.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm to Generate Modular Sequences and Draw Multiple Loops

Formalizes Section 3 (Algorithm 1: "Visualize Modular Sequences on Radial Arms") of Manna and
Chakraborty, *Extending Hridaya Kolam to Multiple Loops: A Study of Non-Coprime Dot--Arm
Structures* (`arXiv:2510.18907v1`).

## Main declarations

- `Papers.arxiv_2510_18907.kolamDotArm`: 1-indexed dot-arm coordinate pair
  $(\mathrm{arm}, \mathrm{dot}) = (k \bmod n, a_k^{(r)}) \in \{0, \dots, n - 1\} \times
  \{1, \dots, m\}$.
- `Papers.arxiv_2510_18907.kolamResDotArm`: 0-indexed dot-arm residue pair
  $(k \bmod n, (k n + r) \bmod m) \in \{0, \dots, n - 1\} \times \{0, \dots, m - 1\}$.
- `Papers.arxiv_2510_18907.kolamLoopLen`: period $L = \mathrm{lcm}(m / \gcd(m, n), n)$ of
  the dot-arm trajectory for each residue class $r$.
- `Papers.arxiv_2510_18907.algo1Run`: executable `while`-loop trace of Algorithm 1 terminating
  at the first repeated `(arm, dot)` pair.
- `Papers.arxiv_2510_18907.algo1Coords` and `Papers.arxiv_2510_18907.algo1ClosedCoords`:
  distinct vertex list of length $L$ and closed loop list of length $L + 1$ returned by
  Algorithm 1.
- `Papers.arxiv_2510_18907.armAngle` and `Papers.arxiv_2510_18907.polarToPlane`: radial arm
  angles $\theta_i = \frac{2\pi i}{n}$ and polar-to-Cartesian embedding into
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2510_18907.polarToPlane_injOn`: injectivity of the polar-to-Cartesian embedding
  on $\{0, \dots, n - 1\} \times \mathbb{N}_{>0}$.

## Source correspondence

- `main.tex`, Section 3, Algorithm 1 (lines 299–331), and
  Section 3.1 (lines 410–418).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_18907

/-- The 1-indexed dot-arm pair $(\mathrm{arm}, \mathrm{dot}) = (k \bmod n, a_k^{(r)})$
computed at iteration $k$ of Algorithm 1. -/
@[expose] def kolamDotArm (m n r k : ℕ) : ℕ × ℕ :=
  (k % n, kolamModDot m n r k)

/-- Unfolding lemma for `kolamDotArm`. -/
theorem kolamDotArm_def (m n r k : ℕ) :
    kolamDotArm m n r k = (k % n, kolamModDot m n r k) :=
  rfl

/-- The 0-indexed dot-arm pair $(k \bmod n, (k n + r) \bmod m)$ used in the counting proof
of Proposition 2. -/
@[expose] def kolamResDotArm (m n r k : ℕ) : ℕ × ℕ :=
  (k % n, kolamResDot m n r k)

/-- Unfolding lemma for `kolamResDotArm`. -/
theorem kolamResDotArm_def (m n r k : ℕ) :
    kolamResDotArm m n r k = (k % n, kolamResDot m n r k) :=
  rfl

/-- The period $L = \mathrm{lcm}(m / \gcd(m, n), n)$ of the dot-arm sequence
$k \mapsto (\mathrm{arm}_k^{(r)}, \mathrm{dot}_k^{(r)})$. -/
@[expose] def kolamLoopLen (m n : ℕ) : ℕ :=
  Nat.lcm (kolamCycleLen m n) n

/-- Unfolding lemma for `kolamLoopLen`. -/
theorem kolamLoopLen_def (m n : ℕ) :
    kolamLoopLen m n = Nat.lcm (kolamCycleLen m n) n :=
  rfl

/-- Open list of distinct `(arm, dot)` vertices collected by Algorithm 1 for residue class $r$
before returning to the initial vertex. -/
@[expose] def algo1Coords (m n r : ℕ) : List (ℕ × ℕ) :=
  (List.range (kolamLoopLen m n)).map (kolamDotArm m n r)

/-- Unfolding lemma for `algo1Coords`. -/
theorem algo1Coords_def (m n r : ℕ) :
    algo1Coords m n r = (List.range (kolamLoopLen m n)).map (kolamDotArm m n r) :=
  rfl

/-- Closed list of `(arm, dot)` coordinates produced by Algorithm 1 after appending the starting
vertex `coords[0]` at the end of the cycle. -/
@[expose] def algo1ClosedCoords (m n r : ℕ) : List (ℕ × ℕ) :=
  algo1Coords m n r ++ [kolamDotArm m n r 0]

/-- Unfolding lemma for `algo1ClosedCoords`. -/
theorem algo1ClosedCoords_def (m n r : ℕ) :
    algo1ClosedCoords m n r = algo1Coords m n r ++ [kolamDotArm m n r 0] :=
  rfl

/-- Bounded-fuel execution of the `while` loop in Algorithm 1: starting at step `k` with
accumulated list `acc`, appends `(k % n, kolamModDot m n r k)` until encountering a previously
visited `(arm, dot)` pair. -/
def algo1LoopAux (m n r : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, acc => acc
  | fuel + 1, k, acc =>
      let pt := kolamDotArm m n r k
      if pt ∈ acc then acc
      else algo1LoopAux m n r fuel (k + 1) (acc ++ [pt])

/-- Full execution of Algorithm 1's `while` loop for residue class $r$, initialized with
`coords = []`, `k = 0`, and fuel `m * n + 1`. -/
def algo1Run (m n r : ℕ) : List (ℕ × ℕ) :=
  algo1LoopAux m n r (m * n + 1) 0 []

/-- Radial arm angle $\theta_i = \frac{2\pi i}{n}$ for arm index $i \in \{0, \dots, n - 1\}$. -/
noncomputable def armAngle (n i : ℕ) : ℝ :=
  2 * Real.pi * (i : ℝ) / (n : ℝ)

/-- Unfolding lemma for `armAngle`. -/
theorem armAngle_def (n i : ℕ) :
    armAngle n i = 2 * Real.pi * (i : ℝ) / (n : ℝ) := by
  unfold armAngle
  rfl

/-- Polar-to-Cartesian embedding of a dot-arm pair `(arm, dot)` into $\mathbb{R}^2$, mapping
$(i, R)$ to $(R \cos \theta_i, R \sin \theta_i)$. -/
noncomputable def polarToPlane (n : ℕ) (p : ℕ × ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.2 : ℝ) * Real.cos (armAngle n p.1), (p.2 : ℝ) * Real.sin (armAngle n p.1)]

/-- Unfolding lemma for `polarToPlane`. -/
theorem polarToPlane_def (n : ℕ) (p : ℕ × ℕ) :
    polarToPlane n p =
      !₂[(p.2 : ℝ) * Real.cos (armAngle n p.1), (p.2 : ℝ) * Real.sin (armAngle n p.1)] := by
  unfold polarToPlane
  rfl

/-- Closed polygonal curve in $\mathbb{R}^2$ traced by Algorithm 1 for residue class $r$. -/
noncomputable def algo1PlanarLoop (m n r : ℕ) : List (EuclideanSpace ℝ (Fin 2)) :=
  (algo1ClosedCoords m n r).map (polarToPlane n)

/-- Unfolding lemma for `algo1PlanarLoop`. -/
theorem algo1PlanarLoop_def (m n r : ℕ) :
    algo1PlanarLoop m n r = (algo1ClosedCoords m n r).map (polarToPlane n) := by
  unfold algo1PlanarLoop
  rfl

/-! ### Exact periodicity and termination of Algorithm 1 -/

/-- For positive $m$ and $n$, the loop period $L = \mathrm{lcm}(m / \gcd(m, n), n)$ is
positive. -/
theorem kolamLoopLen_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    0 < kolamLoopLen m n := by
  rw [kolamLoopLen_def]
  exact Nat.lcm_pos (kolamCycleLen_pos hm n) hn

/-- For positive $m$ and $n$, the loop period $L = \mathrm{lcm}(m / \gcd(m, n), n)$ divides
$m \cdot n$. -/
theorem kolamLoopLen_dvd_mul (m n : ℕ) :
    kolamLoopLen m n ∣ m * n := by
  rw [kolamLoopLen_def]
  exact Nat.lcm_dvd (dvd_mul_of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m n)) n)
    (dvd_mul_left n m)

/-- Two step indices $k, k' \in \mathbb{N}$ produce the same dot-arm pair
$(\mathrm{arm}, \mathrm{dot})$ if and only if $L = \mathrm{lcm}(m / \gcd(m, n), n)$ divides
$(k : \mathbb{Z}) - k'$. -/
theorem kolamDotArm_eq_iff {m : ℕ} (hm : 0 < m) (n r k k' : ℕ) :
    kolamDotArm m n r k = kolamDotArm m n r k' ↔
      ((kolamLoopLen m n : ℤ) ∣ (k : ℤ) - (k' : ℤ)) := by
  rw [kolamDotArm_def, kolamDotArm_def, Prod.mk.injEq, kolamModDot_eq_iff hm, kolamLoopLen_def]
  have harm : k % n = k' % n ↔ ((n : ℤ) ∣ (k : ℤ) - (k' : ℤ)) := by
    rw [← Nat.ModEq, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd, dvd_sub_comm]
  have h1 : ((kolamCycleLen m n : ℤ) ∣ (k : ℤ) - (k' : ℤ)) ↔
      kolamCycleLen m n ∣ ((k : ℤ) - (k' : ℤ)).natAbs := Int.ofNat_dvd_left
  have h2 : ((n : ℤ) ∣ (k : ℤ) - (k' : ℤ)) ↔
      n ∣ ((k : ℤ) - (k' : ℤ)).natAbs := Int.ofNat_dvd_left
  have h3 : ((Nat.lcm (kolamCycleLen m n) n : ℤ) ∣ (k : ℤ) - (k' : ℤ)) ↔
      Nat.lcm (kolamCycleLen m n) n ∣ ((k : ℤ) - (k' : ℤ)).natAbs := Int.ofNat_dvd_left
  rw [harm, h1, h2, h3, Nat.lcm_dvd_iff, and_comm]

/-- Two step indices $k, k' \in \mathbb{N}$ produce the same 0-indexed dot-arm pair if and only if
$L = \mathrm{lcm}(m / \gcd(m, n), n)$ divides $(k : \mathbb{Z}) - k'$. -/
theorem kolamResDotArm_eq_iff {m : ℕ} (hm : 0 < m) (n r k k' : ℕ) :
    kolamResDotArm m n r k = kolamResDotArm m n r k' ↔
      ((kolamLoopLen m n : ℤ) ∣ (k : ℤ) - (k' : ℤ)) := by
  rw [kolamResDotArm_def, kolamResDotArm_def, Prod.mk.injEq, ← kolamModDot_eq_iff_kolamResDot_eq,
    ← Prod.mk.injEq, ← kolamDotArm_def, ← kolamDotArm_def]
  exact kolamDotArm_eq_iff hm n r k k'

/-- The dot-arm sequence is periodic with exact period $L = \mathrm{lcm}(m / \gcd(m, n), n)$. -/
theorem kolamDotArm_periodic {m : ℕ} (hm : 0 < m) (n r k : ℕ) :
    kolamDotArm m n r (k + kolamLoopLen m n) = kolamDotArm m n r k := by
  rw [kolamDotArm_eq_iff hm]
  refine ⟨1, ?_⟩
  push_cast
  ring

/-- The first $L = \mathrm{lcm}(m / \gcd(m, n), n)$ dot-arm pairs generated by Algorithm 1 are
pairwise distinct. -/
theorem algo1Coords_nodup {m : ℕ} (hm : 0 < m) (n r : ℕ) :
    (algo1Coords m n r).Nodup := by
  rw [algo1Coords_def, List.nodup_map_iff_inj_on List.nodup_range]
  intro k hk k' hk' heq
  rw [List.mem_range] at hk hk'
  rw [kolamDotArm_eq_iff hm] at heq
  obtain ⟨q, hq⟩ := heq
  set L : ℤ := (kolamLoopLen m n : ℤ)
  have hlt : -L < (k : ℤ) - (k' : ℤ) ∧ (k : ℤ) - (k' : ℤ) < L := by
    constructor <;> omega
  have hq0 : q = 0 := by nlinarith
  subst hq0
  omega

/-- The dot-arm trajectory closes back to its initial coordinate at step $L$:
`kolamDotArm m n r (kolamLoopLen m n) = kolamDotArm m n r 0`. -/
theorem algo1Coords_closes {m : ℕ} (hm : 0 < m) (n r : ℕ) :
    kolamDotArm m n r (kolamLoopLen m n) = kolamDotArm m n r 0 := by
  simpa using kolamDotArm_periodic hm n r 0

/-- Helper lemma proving that `algo1LoopAux` steps through `k, k + 1, ..., L - 1` and halts at
step `L` when `acc = (List.range k).map (kolamDotArm m n r)`. -/
private theorem algo1LoopAux_eq_of_le {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    {fuel k : ℕ} (hk : k ≤ kolamLoopLen m n) (hfuel : kolamLoopLen m n - k < fuel) :
    algo1LoopAux m n r fuel k ((List.range k).map (kolamDotArm m n r)) =
      algo1Coords m n r := by
  obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hk
  induction rem generalizing k fuel with
  | zero =>
      simp only [add_zero] at hrem
      subst hrem
      cases fuel with
      | zero => omega
      | succ fuel' =>
          unfold algo1LoopAux
          have hmem : kolamDotArm m n r (kolamLoopLen m n) ∈
              (List.range (kolamLoopLen m n)).map (kolamDotArm m n r) := by
            rw [algo1Coords_closes hm, List.mem_map]
            exact ⟨0, List.mem_range.mpr (kolamLoopLen_pos hm hn), rfl⟩
          simp [hmem, algo1Coords_def]
  | succ rem' ih =>
      cases fuel with
      | zero => omega
      | succ fuel' =>
          unfold algo1LoopAux
          have hk_lt : k < kolamLoopLen m n := by omega
          have hnmem : kolamDotArm m n r k ∉
              (List.range k).map (kolamDotArm m n r) := by
            rw [List.mem_map]
            rintro ⟨j, hj, heq⟩
            rw [List.mem_range] at hj
            have hnodup := algo1Coords_nodup hm n r
            rw [algo1Coords_def, List.nodup_map_iff_inj_on List.nodup_range] at hnodup
            have hjk := hnodup j (List.mem_range.mpr (by omega))
              k (List.mem_range.mpr hk_lt) heq
            omega
          simp only [hnmem, ↓reduceIte]
          have hacc : (List.range k).map (kolamDotArm m n r) ++ [kolamDotArm m n r k] =
              (List.range (k + 1)).map (kolamDotArm m n r) := by
            rw [List.range_succ, List.map_append, List.map_singleton]
          rw [hacc]
          exact ih (by omega) (by omega) (by omega)

/-- **Algorithm 1 termination and correctness**: For all positive integers $m$ and $n$ and
every residue $r$, the `while` loop of Algorithm 1 terminates at step
$L = \mathrm{lcm}(m / \gcd(m, n), n)$ and outputs the exact $L$-element list `algo1Coords m n r`
of distinct dot-arm coordinates. -/
theorem algo1Run_eq_algo1Coords {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (r : ℕ) :
    algo1Run m n r = algo1Coords m n r := by
  unfold algo1Run
  have hL_le : kolamLoopLen m n ≤ m * n :=
    Nat.le_of_dvd (Nat.mul_pos hm hn) (kolamLoopLen_dvd_mul m n)
  simpa using algo1LoopAux_eq_of_le hm hn (Nat.zero_le _) (by omega)

/-! ### Polar-to-Cartesian geometry of radial arms -/

/-- The polar-to-Cartesian embedding `polarToPlane n` is injective on valid radial dot-arm
coordinates $\{(i, R) \in \mathbb{N} \times \mathbb{N} \mid i < n \wedge 0 < R\}$. -/
theorem polarToPlane_injOn {n : ℕ} (hn : 0 < n) :
    Set.InjOn (polarToPlane n) {p : ℕ × ℕ | p.1 < n ∧ 0 < p.2} := by
  rintro ⟨i₁, R₁⟩ ⟨hi₁, hR₁⟩ ⟨i₂, R₂⟩ ⟨hi₂, hR₂⟩ heq
  rw [polarToPlane_def, polarToPlane_def] at heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) heq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := Nat.cast_pos.mpr hR₁
  have hR₂_pos : (0 : ℝ) < (R₂ : ℝ) := Nat.cast_pos.mpr hR₂
  have hsq : ((R₁ : ℝ)) ^ 2 = ((R₂ : ℝ)) ^ 2 := by
    calc
      ((R₁ : ℝ)) ^ 2 = ((R₁ : ℝ) * Real.cos (armAngle n i₁)) ^ 2 +
          ((R₁ : ℝ) * Real.sin (armAngle n i₁)) ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq (armAngle n i₁)
        nlinarith
      _ = ((R₂ : ℝ) * Real.cos (armAngle n i₂)) ^ 2 +
          ((R₂ : ℝ) * Real.sin (armAngle n i₂)) ^ 2 := by
        rw [h0, h1]
      _ = ((R₂ : ℝ)) ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq (armAngle n i₂)
        nlinarith
  have hR_real : (R₁ : ℝ) = (R₂ : ℝ) := by nlinarith
  have hR_eq : R₁ = R₂ := Nat.cast_injective hR_real
  subst hR_eq
  have hcos : Real.cos (armAngle n i₁) = Real.cos (armAngle n i₂) :=
    mul_left_cancel₀ hR₁_pos.ne' h0
  have hsin : Real.sin (armAngle n i₁) = Real.sin (armAngle n i₂) :=
    mul_left_cancel₀ hR₁_pos.ne' h1
  have hexp : Complex.exp ((armAngle n i₁ : ℂ) * Complex.I) =
      Complex.exp ((armAngle n i₂ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    exact Complex.ext (by simp [Complex.cos_ofReal_re, hcos])
      (by simp [Complex.sin_ofReal_re, hsin])
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat,
    Complex.im_ofNat] at him
  rw [armAngle_def, armAngle_def] at him
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hi_eq : (i₁ : ℝ) = (i₂ : ℝ) + (k : ℝ) * (n : ℝ) := by
    field_simp [hn_ne] at him
    ring_nf at him
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hpi_ne)
    linarith
  have hi_int : (i₁ : ℤ) = (i₂ : ℤ) + k * (n : ℤ) := by exact_mod_cast hi_eq
  have hk0 : k = 0 := by
    have hlt1 : -(n : ℤ) < (i₁ : ℤ) - (i₂ : ℤ) := by omega
    have hlt2 : (i₁ : ℤ) - (i₂ : ℤ) < (n : ℤ) := by omega
    nlinarith
  subst hk0
  have hi_nat : i₁ = i₂ := by omega
  subst hi_nat
  rfl

/-- All open vertices of the planar curve `algo1Coords m n r` are distinct in $\mathbb{R}^2$
whenever $0 < m$ and $0 < n$. -/
theorem algo1PlanarOpen_nodup {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (r : ℕ) :
    ((algo1Coords m n r).map (polarToPlane n)).Nodup := by
  rw [List.nodup_map_iff_inj_on (algo1Coords_nodup hm n r)]
  intro p hp q hq heq
  apply polarToPlane_injOn hn _ _ heq
  · rw [algo1Coords_def, List.mem_map] at hp
    obtain ⟨k, _, rfl⟩ := hp
    exact ⟨Nat.mod_lt k hn, one_le_kolamModDot hm n r k⟩
  · rw [algo1Coords_def, List.mem_map] at hq
    obtain ⟨k, _, rfl⟩ := hq
    exact ⟨Nat.mod_lt k hn, one_le_kolamModDot hm n r k⟩

end Papers.arxiv_2510_18907
