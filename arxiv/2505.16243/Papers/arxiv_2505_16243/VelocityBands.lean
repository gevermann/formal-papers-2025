module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Rossmanith, Christine Vaughan, "A
   novel splitting method for Vlasov-Ampere", arXiv:2505.16243v1,
   https://arxiv.org/abs/2505.16243v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16243.VlasovAmpere
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Velocity-Band Mesh, Local Moments, and Moment Balance Equations

Formalizes the velocity-band discretization of $[V_{\min}, V_{\max}]$ into $N_v$ uniform bands,
local fluid moments $\mathbb{M}_\ell^{(j)}$, the global moment sum decomposition
$\mathbb{M}_\ell = \sum_{j} \mathbb{M}_\ell^{(j)}$, and the integration-by-parts derivation of
the local moment balance equations from the 1D1V Vlasov equation.

## Main declarations

- `Papers.arxiv_2505_16243.velocityStep`: uniform velocity band width
  $\Delta v = (V_{\max} - V_{\min}) / N_v$.
- `Papers.arxiv_2505_16243.bandCenter`: center $v_j$ of velocity band `j : Fin Nv`.
- `Papers.arxiv_2505_16243.bandLower`, `Papers.arxiv_2505_16243.bandUpper`: lower and upper
  interfaces $v_{j - 1/2}$ and $v_{j + 1/2}$ of band `j : Fin Nv`.
- `Papers.arxiv_2505_16243.localMoment`: $\ell$-th local velocity moment
  $\mathbb{M}_\ell^{(j)}(g) = \int_{v_{j-1/2}}^{v_{j+1/2}} v^\ell g(v)\,dv$.
- `Papers.arxiv_2505_16243.localMomentVec`: five-component local moment vector
  $\underline{\mathbb{M}}^{(j)} \in \mathbb{R}^5$ ($\ell = 0, 1, 2, 3, 4$).
- `Papers.arxiv_2505_16243.globalMoment`, `Papers.arxiv_2505_16243.globalMomentVec`: global
  moments summed across all $N_v$ velocity bands.
- `Papers.arxiv_2505_16243.globalMoment_eq_intervalIntegral`: additivity identity
  $\sum_{j=0}^{N_v - 1} \mathbb{M}_\ell^{(j)}(g) = \int_{V_{\min}}^{V_{\max}} v^\ell g(v)\,dv$.
- `Papers.arxiv_2505_16243.localMoment_deriv_v_eq`: integration-by-parts formula for
  $\int_{v_{j-1/2}}^{v_{j+1/2}} v^\ell g'(v)\,dv$.
- `Papers.arxiv_2505_16243.localMoment_vlasov_balance`: local moment balance equation derived by
  multiplying the Vlasov PDE by $v^\ell$ and integrating over $[v_{j-1/2}, v_{j+1/2}]$.

## Source correspondence

- `mom_closure.tex` (`\label{sec:closure}`, lines 2–29):
  `\label{eqn:dv}`, local moments, and local moment evolution.
  Zero-based `j : Fin Nv` corresponds to $1$-based $j + 1 \in \{1, \dots, N_v\}$ in the source.
- Formalized from `arXiv:2505.16243v1` (submitted 2025-05-22).

## Formalization Notes

None in this subsection.
-/

@[expose] public section

namespace Papers.arxiv_2505_16243

open MeasureTheory

/-! ### Uniform velocity-band mesh geometry -/

/-- Velocity band width $\Delta v = (V_{\max} - V_{\min}) / N_v$. -/
noncomputable def velocityStep (Vmin Vmax : ℝ) (Nv : ℕ) : ℝ :=
  (Vmax - Vmin) / (Nv : ℝ)

theorem velocityStep_def (Vmin Vmax : ℝ) (Nv : ℕ) :
    velocityStep Vmin Vmax Nv = (Vmax - Vmin) / (Nv : ℝ) := rfl

/-- Center $v_j = V_{\min} + (j + 1/2)\Delta v$ of velocity band `j : Fin Nv`
(corresponding to $1$-based index $j + 1 \in \{1, \dots, N_v\}$). -/
noncomputable def bandCenter (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) : ℝ :=
  Vmin + ((j.val : ℝ) + 1 / 2) * velocityStep Vmin Vmax Nv

theorem bandCenter_def (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) :
    bandCenter Vmin Vmax Nv j = Vmin + ((j.val : ℝ) + 1 / 2) * velocityStep Vmin Vmax Nv := rfl

/-- Lower velocity interface $v_{j - 1/2} = v_j - \Delta v / 2$ of band `j : Fin Nv`. -/
noncomputable def bandLower (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) : ℝ :=
  bandCenter Vmin Vmax Nv j - velocityStep Vmin Vmax Nv / 2

theorem bandLower_def (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) :
    bandLower Vmin Vmax Nv j = bandCenter Vmin Vmax Nv j - velocityStep Vmin Vmax Nv / 2 := rfl

/-- Upper velocity interface $v_{j + 1/2} = v_j + \Delta v / 2$ of band `j : Fin Nv`. -/
noncomputable def bandUpper (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) : ℝ :=
  bandCenter Vmin Vmax Nv j + velocityStep Vmin Vmax Nv / 2

theorem bandUpper_def (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) :
    bandUpper Vmin Vmax Nv j = bandCenter Vmin Vmax Nv j + velocityStep Vmin Vmax Nv / 2 := rfl

/-- Simplified expression $v_{j - 1/2} = V_{\min} + j \Delta v$. -/
theorem bandLower_eq (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) :
    bandLower Vmin Vmax Nv j = Vmin + (j.val : ℝ) * velocityStep Vmin Vmax Nv := by
  rw [bandLower_def, bandCenter_def]
  ring

/-- Simplified expression $v_{j + 1/2} = V_{\min} + (j + 1) \Delta v$. -/
theorem bandUpper_eq (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) :
    bandUpper Vmin Vmax Nv j = Vmin + ((j.val : ℝ) + 1) * velocityStep Vmin Vmax Nv := by
  rw [bandUpper_def, bandCenter_def]
  ring

/-- Width of every velocity band equals $\Delta v$: $v_{j + 1/2} - v_{j - 1/2} = \Delta v$. -/
@[simp]
theorem bandUpper_sub_bandLower (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) :
    bandUpper Vmin Vmax Nv j - bandLower Vmin Vmax Nv j = velocityStep Vmin Vmax Nv := by
  rw [bandUpper_def, bandLower_def]
  ring

/-- Midpoint of each velocity band equals its center:
$(v_{j - 1/2} + v_{j + 1/2}) / 2 = v_j$. -/
@[simp]
theorem bandLower_add_bandUpper_div_two (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) :
    (bandLower Vmin Vmax Nv j + bandUpper Vmin Vmax Nv j) / 2 = bandCenter Vmin Vmax Nv j := by
  rw [bandLower_def, bandUpper_def]
  ring

/-- Lower interface of the first velocity band equals $V_{\min}$. -/
@[simp]
theorem bandLower_zero (Vmin Vmax : ℝ) {Nv : ℕ} (hNv : 0 < Nv) :
    bandLower Vmin Vmax Nv ⟨0, hNv⟩ = Vmin := by
  simp [bandLower_eq]

/-- Upper interface of the last velocity band equals $V_{\max}$ (for $N_v \ge 1$). -/
@[simp]
theorem bandUpper_last (Vmin Vmax : ℝ) {Nv : ℕ} (hNv : 0 < Nv) :
    bandUpper Vmin Vmax Nv ⟨Nv - 1, Nat.sub_lt hNv Nat.one_pos⟩ = Vmax := by
  rw [bandUpper_eq, velocityStep_def]
  have hNv_ne : (Nv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNv)
  have hcast : ((Nv - 1 : ℕ) : ℝ) + 1 = (Nv : ℝ) := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hNv), Nat.cast_one]
    ring
  rw [hcast, mul_div_cancel₀ _ hNv_ne]
  ring

/-- **Interface coincidence across adjacent velocity bands**: $v_{j + 1/2} = v_{(j+1) - 1/2}$. -/
theorem bandUpper_eq_bandLower_succ (Vmin Vmax : ℝ) (Nv : ℕ)
    {j : ℕ} (hj : j + 1 < Nv) :
    bandUpper Vmin Vmax Nv ⟨j, Nat.lt_of_succ_lt hj⟩ =
      bandLower Vmin Vmax Nv ⟨j + 1, hj⟩ := by
  rw [bandUpper_eq, bandLower_eq, Nat.cast_add, Nat.cast_one]

/-! ### Local and global fluid velocity moments -/

/-- $\ell$-th local velocity moment
$\mathbb{M}_\ell^{(j)}(g) = \int_{v_{j-1/2}}^{v_{j+1/2}} v^\ell g(v)\,dv$
in velocity band `j : Fin Nv`. -/
noncomputable def localMoment (Vmin Vmax : ℝ) (Nv : ℕ) (l : ℕ) (j : Fin Nv) (g : ℝ → ℝ) : ℝ :=
  ∫ v in bandLower Vmin Vmax Nv j..bandUpper Vmin Vmax Nv j, v ^ l * g v

theorem localMoment_def (Vmin Vmax : ℝ) (Nv : ℕ) (l : ℕ) (j : Fin Nv) (g : ℝ → ℝ) :
    localMoment Vmin Vmax Nv l j g =
      ∫ v in bandLower Vmin Vmax Nv j..bandUpper Vmin Vmax Nv j, v ^ l * g v := rfl

@[simp]
theorem localMoment_zero_fun (Vmin Vmax : ℝ) (Nv : ℕ) (l : ℕ) (j : Fin Nv) :
    localMoment Vmin Vmax Nv l j (fun _ ↦ 0) = 0 := by
  simp [localMoment_def]

/-- Five-component local fluid moment vector
$\underline{\mathbb{M}}^{(j)}(g) = (\mathbb{M}_0^{(j)}(g), \dots, \mathbb{M}_4^{(j)}(g))^\top
\in \mathbb{R}^5$. -/
noncomputable def localMomentVec (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) (g : ℝ → ℝ) : Fin 5 → ℝ :=
  fun l ↦ localMoment Vmin Vmax Nv l.val j g

theorem localMomentVec_def (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) (g : ℝ → ℝ) :
    localMomentVec Vmin Vmax Nv j g = fun l ↦ localMoment Vmin Vmax Nv l.val j g := rfl

@[simp]
theorem localMomentVec_apply (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) (g : ℝ → ℝ) (l : Fin 5) :
    localMomentVec Vmin Vmax Nv j g l = localMoment Vmin Vmax Nv l.val j g := rfl

/-- $\ell$-th global fluid moment $\mathbb{M}_\ell(g) = \sum_{j} \mathbb{M}_\ell^{(j)}(g)$ summed
across all $N_v$ velocity bands. -/
noncomputable def globalMoment (Vmin Vmax : ℝ) (Nv : ℕ) (l : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∑ j : Fin Nv, localMoment Vmin Vmax Nv l j g

theorem globalMoment_def (Vmin Vmax : ℝ) (Nv : ℕ) (l : ℕ) (g : ℝ → ℝ) :
    globalMoment Vmin Vmax Nv l g = ∑ j : Fin Nv, localMoment Vmin Vmax Nv l j g := rfl

/-- Five-component global fluid moment vector
$\underline{\mathbb{M}}(g) = \sum_{j} \underline{\mathbb{M}}^{(j)}(g) \in \mathbb{R}^5$. -/
noncomputable def globalMomentVec (Vmin Vmax : ℝ) (Nv : ℕ) (g : ℝ → ℝ) : Fin 5 → ℝ :=
  ∑ j : Fin Nv, localMomentVec Vmin Vmax Nv j g

theorem globalMomentVec_def (Vmin Vmax : ℝ) (Nv : ℕ) (g : ℝ → ℝ) :
    globalMomentVec Vmin Vmax Nv g = ∑ j : Fin Nv, localMomentVec Vmin Vmax Nv j g := rfl

@[simp]
theorem globalMomentVec_apply (Vmin Vmax : ℝ) (Nv : ℕ) (g : ℝ → ℝ) (l : Fin 5) :
    globalMomentVec Vmin Vmax Nv g l = globalMoment Vmin Vmax Nv l.val g := by
  simp [globalMomentVec_def, globalMoment_def, Finset.sum_apply]

private theorem intervalIntegrable_bandPrefix (Vmin Vmax : ℝ) (Nv : ℕ) (h : ℝ → ℝ) :
    ∀ k : ℕ,
      (∀ m < k, IntervalIntegrable h volume
        (Vmin + (m : ℝ) * velocityStep Vmin Vmax Nv)
        (Vmin + ((m : ℝ) + 1) * velocityStep Vmin Vmax Nv)) →
      IntervalIntegrable h volume Vmin (Vmin + (k : ℝ) * velocityStep Vmin Vmax Nv)
  | 0, _ => by simp
  | k + 1, hint => by
    have ih := intervalIntegrable_bandPrefix Vmin Vmax Nv h k
      (fun m hm ↦ hint m (Nat.lt_succ_of_lt hm))
    have hlast := hint k (Nat.lt_succ_self k)
    rw [Nat.cast_add, Nat.cast_one]
    exact ih.trans hlast

private theorem sum_fin_intervalIntegral (Vmin Vmax : ℝ) (Nv : ℕ) (h : ℝ → ℝ) :
    ∀ k (_hk : k ≤ Nv),
      (∀ m < k, IntervalIntegrable h volume
        (Vmin + (m : ℝ) * velocityStep Vmin Vmax Nv)
        (Vmin + ((m : ℝ) + 1) * velocityStep Vmin Vmax Nv)) →
      (∑ m ∈ Finset.range k, ∫ v in
        (Vmin + (m : ℝ) * velocityStep Vmin Vmax Nv)..
        (Vmin + ((m : ℝ) + 1) * velocityStep Vmin Vmax Nv), h v) =
        ∫ v in Vmin..(Vmin + (k : ℝ) * velocityStep Vmin Vmax Nv), h v
  | 0, _, _ => by simp
  | k + 1, hk, hint => by
    rw [Finset.sum_range_succ,
      sum_fin_intervalIntegral Vmin Vmax Nv h k (Nat.le_of_succ_le hk)
        (fun m hm ↦ hint m (Nat.lt_succ_of_lt hm))]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_bandPrefix Vmin Vmax Nv h k
        (fun m hm ↦ hint m (Nat.lt_succ_of_lt hm)))
      (hint k (Nat.lt_succ_self k))
    rw [Nat.cast_add, Nat.cast_one]
    exact hadj

/-- **Global moment integral decomposition**: for $N_v \ge 1$ and $v \mapsto v^\ell g(v)$
integrable on every velocity band, the sum of local moments across all $N_v$ bands equals the full
truncated-domain velocity integral $\int_{V_{\min}}^{V_{\max}} v^\ell g(v)\,dv$. -/
theorem globalMoment_eq_intervalIntegral
    (Vmin Vmax : ℝ) {Nv : ℕ} (hNv : 0 < Nv) (l : ℕ) {g : ℝ → ℝ}
    (hint : ∀ j : Fin Nv, IntervalIntegrable (fun v ↦ v ^ l * g v) volume
      (bandLower Vmin Vmax Nv j) (bandUpper Vmin Vmax Nv j)) :
    globalMoment Vmin Vmax Nv l g = ∫ v in Vmin..Vmax, v ^ l * g v := by
  rw [globalMoment_def, Finset.sum_fin_eq_sum_range]
  have hrewrite :
      (∑ m ∈ Finset.range Nv,
        if hm : m < Nv then localMoment Vmin Vmax Nv l ⟨m, hm⟩ g else 0) =
      ∑ m ∈ Finset.range Nv, ∫ v in
        (Vmin + (m : ℝ) * velocityStep Vmin Vmax Nv)..
        (Vmin + ((m : ℝ) + 1) * velocityStep Vmin Vmax Nv), v ^ l * g v := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m < Nv := Finset.mem_range.mp hm
    simp only [hm', ↓reduceDIte, localMoment_def, bandLower_eq, bandUpper_eq]
  rw [hrewrite, sum_fin_intervalIntegral Vmin Vmax Nv (fun v ↦ v ^ l * g v) Nv le_rfl]
  · have hNv_ne : (Nv : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNv)
    have hend : Vmin + (Nv : ℝ) * velocityStep Vmin Vmax Nv = Vmax := by
      rw [velocityStep_def, mul_div_cancel₀ _ hNv_ne]
      ring
    rw [hend]
  · intro m hm
    have hjm := hint ⟨m, hm⟩
    rwa [bandLower_eq, bandUpper_eq] at hjm

/-! ### Integration-by-parts derivation of the local moment equations -/

/-- **Velocity integration by parts on band `j`**: for any $C^1$ function
$g : \mathbb{R} \to \mathbb{R}$ and moment order $\ell \in \mathbb{N}$,
$\int_{v_{j-1/2}}^{v_{j+1/2}} v^\ell g'(v)\,dv = v_{j+1/2}^\ell g(v_{j+1/2}) -
v_{j-1/2}^\ell g(v_{j-1/2}) - \ell \, \mathbb{M}_{\ell-1}^{(j)}(g)$. -/
theorem localMoment_deriv_v_eq
    (Vmin Vmax : ℝ) (Nv : ℕ) (l : ℕ) (j : Fin Nv) {g : ℝ → ℝ}
    (hg_deriv : ∀ v ∈ Set.uIcc (bandLower Vmin Vmax Nv j) (bandUpper Vmin Vmax Nv j),
      HasDerivAt g (deriv g v) v)
    (hg'_int : IntervalIntegrable (deriv g) volume
      (bandLower Vmin Vmax Nv j) (bandUpper Vmin Vmax Nv j)) :
    (∫ v in bandLower Vmin Vmax Nv j..bandUpper Vmin Vmax Nv j, v ^ l * deriv g v) =
      bandUpper Vmin Vmax Nv j ^ l * g (bandUpper Vmin Vmax Nv j) -
        bandLower Vmin Vmax Nv j ^ l * g (bandLower Vmin Vmax Nv j) -
        (l : ℝ) * localMoment Vmin Vmax Nv (l - 1) j g := by
  have hu : ∀ v ∈ Set.uIcc (bandLower Vmin Vmax Nv j) (bandUpper Vmin Vmax Nv j),
      HasDerivAt (fun x : ℝ ↦ x ^ l) ((l : ℝ) * v ^ (l - 1)) v := fun v _ ↦ by
    simpa using hasDerivAt_pow l v
  have hu'_int : IntervalIntegrable (fun v : ℝ ↦ (l : ℝ) * v ^ (l - 1)) volume
      (bandLower Vmin Vmax Nv j) (bandUpper Vmin Vmax Nv j) :=
    ((continuous_const.mul (continuous_pow (l - 1))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hg_deriv hu'_int hg'_int,
    localMoment_def, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  ring

/-- **Local moment balance equation**: multiplying the 1D1V Vlasov equation
$f_{,t} + v f_{,x} - E(t,x) f_{,v} = 0$ by $v^\ell$ and integrating over band
$[v_{j-1/2}, v_{j+1/2}]$ yields
$\int_{v_{j-1/2}}^{v_{j+1/2}} v^\ell f_{,t}\,dv +
\int_{v_{j-1/2}}^{v_{j+1/2}} v^{\ell+1} f_{,x}\,dv -
\left(E(t,x) v_{j+1/2}^\ell f(t,x,v_{j+1/2}) - E(t,x) v_{j-1/2}^\ell f(t,x,v_{j-1/2})\right) =
-\ell \, \mathbb{M}_{\ell-1}^{(j)}(f(t,x,\cdot)) E(t,x)$. -/
theorem localMoment_vlasov_balance
    {f : ℝ → ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ} {T X : Set ℝ}
    (hvlasov : IsVlasovEquation f E T X) {t : ℝ} (ht : t ∈ T) {x : ℝ} (hx : x ∈ X)
    (Vmin Vmax : ℝ) (Nv : ℕ) (l : ℕ) (j : Fin Nv)
    (hint_t : IntervalIntegrable (fun v ↦ v ^ l * deriv (fun s ↦ f s x v) t) volume
      (bandLower Vmin Vmax Nv j) (bandUpper Vmin Vmax Nv j))
    (hint_x : IntervalIntegrable (fun v ↦ v ^ (l + 1) * deriv (fun y ↦ f t y v) x) volume
      (bandLower Vmin Vmax Nv j) (bandUpper Vmin Vmax Nv j))
    (hg_deriv : ∀ v ∈ Set.uIcc (bandLower Vmin Vmax Nv j) (bandUpper Vmin Vmax Nv j),
      HasDerivAt (fun u ↦ f t x u) (deriv (fun u ↦ f t x u) v) v)
    (hg'_int : IntervalIntegrable (deriv (fun u ↦ f t x u)) volume
      (bandLower Vmin Vmax Nv j) (bandUpper Vmin Vmax Nv j)) :
    (∫ v in bandLower Vmin Vmax Nv j..bandUpper Vmin Vmax Nv j,
      v ^ l * deriv (fun s ↦ f s x v) t) +
    (∫ v in bandLower Vmin Vmax Nv j..bandUpper Vmin Vmax Nv j,
      v ^ (l + 1) * deriv (fun y ↦ f t y v) x) -
    (E t x * bandUpper Vmin Vmax Nv j ^ l * f t x (bandUpper Vmin Vmax Nv j) -
      E t x * bandLower Vmin Vmax Nv j ^ l * f t x (bandLower Vmin Vmax Nv j)) =
    -((l : ℝ) * localMoment Vmin Vmax Nv (l - 1) j (f t x) * E t x) := by
  have hpoint : ∀ v : ℝ,
      v ^ l * deriv (fun s ↦ f s x v) t + v ^ (l + 1) * deriv (fun y ↦ f t y v) x =
        E t x * (v ^ l * deriv (fun u ↦ f t x u) v) := fun v ↦ by
    have hv := hvlasov t ht x hx v
    have hpow : v ^ (l + 1) = v ^ l * v := pow_succ v l
    calc
      v ^ l * deriv (fun s ↦ f s x v) t + v ^ (l + 1) * deriv (fun y ↦ f t y v) x
          = v ^ l * (deriv (fun s ↦ f s x v) t + v * deriv (fun y ↦ f t y v) x) := by
            rw [hpow]; ring
      _ = v ^ l * (E t x * deriv (fun u ↦ f t x u) v) := by
            rw [sub_eq_zero.mp hv]
      _ = E t x * (v ^ l * deriv (fun u ↦ f t x u) v) := by ring
  have hsum :
      (∫ v in bandLower Vmin Vmax Nv j..bandUpper Vmin Vmax Nv j,
        v ^ l * deriv (fun s ↦ f s x v) t) +
      (∫ v in bandLower Vmin Vmax Nv j..bandUpper Vmin Vmax Nv j,
        v ^ (l + 1) * deriv (fun y ↦ f t y v) x) =
      E t x * ∫ v in bandLower Vmin Vmax Nv j..bandUpper Vmin Vmax Nv j,
        v ^ l * deriv (fun u ↦ f t x u) v := by
    rw [← intervalIntegral.integral_add hint_t hint_x, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ ↦ hpoint v
  rw [hsum, localMoment_deriv_v_eq Vmin Vmax Nv l j hg_deriv hg'_int]
  ring

end Papers.arxiv_2505_16243

end
