module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meggie Marschner, Mathias Staudigl,
   "Tikhonov regularized exterior penalty methods for hierarchical variational inequalities",
   arXiv:2508.20872, https://arxiv.org/abs/2508.20872. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20872.Preliminaries

/-!
# Inexact Krasnoselskii–Mann Double-Loop Algorithm (`IKM`) and Stopping Error Bounds

Formalization of Section 3 of Marschner and Staudigl (`arXiv:2508.20872`):

1. **Inner-loop inertial-relaxed forward-backward iterations**: the coupled sequences
   $z^k = v^k + \tau_k(v^k - v^{k-1})$ and
   $v^{k+1} = (1 - \theta_k) z^k + \theta_k (T_{\gamma_k}(z^k) + \delta_k)$ (`ikmInnerPair`,
   `ikmV`, `ikmZ`), together with algebraic recurrence and residual identities.
2. **Operational stopping time**: $\mathbb{K}_{\alpha,\beta}(\varepsilon, w) = \inf\{k \ge 1 \mid
   \|v^{k+1} - z^k\| \le \varepsilon\}$ (`ikmStoppingTime`), with membership, minimality, and
   totalized-value (`0` on empty stopping set) characterizations.
3. **Exact and inexact stopping error bounds**:
   - Exact contraction stopping bound (`norm_ikmZ_sub_auxSol_le_of_exact`,
     `norm_ikmV_succ_sub_auxSol_le_of_exact`):
     $\|z^k - \bar{u}\| \le \frac{\varepsilon}{\theta_k (1 - q_k)}$.
   - Inexact merit-based stopping bound (`norm_ikmZ_sub_auxSol_le_of_inexact`,
     `norm_ikmV_succ_sub_auxSol_le_of_inexact`, `norm_ikmZ_stopping_le`,
     `norm_ikmV_succ_stopping_le`):
     $\|z^k - \bar{u}\| \le \frac{1 + \gamma_t L_{\alpha,\beta_t}}{\alpha \theta_k \gamma_t}
     (\|v^{k+1} - z^k\| + \theta_k \|\delta_k\|)$, including the repaired denominator factor
     $\gamma_t$ and the triangle-inequality term for $w^{t+1} = v^{K_t + 1}$.
4. **Outer-loop anchor sequence**: `ikmOuterW` updating $w^{t+1} = v^{K_t + 1}$ with inner
   initialization $v^0 = v^1 = w^t$.

## Main declarations

- `Papers.arxiv_2508_20872.ikmInnerPair`, `Papers.arxiv_2508_20872.ikmV`,
  `Papers.arxiv_2508_20872.ikmZ`, `Papers.arxiv_2508_20872.ikmV_zero`,
  `Papers.arxiv_2508_20872.ikmV_one`, `Papers.arxiv_2508_20872.ikmZ_succ`,
  `Papers.arxiv_2508_20872.ikmV_succ_succ`.
- `Papers.arxiv_2508_20872.ikmStoppingTime`,
  `Papers.arxiv_2508_20872.one_le_ikmStoppingTime_of_exists`,
  `Papers.arxiv_2508_20872.norm_sub_le_of_exists_ikmStoppingTime`.
- `Papers.arxiv_2508_20872.norm_ikmZ_sub_auxSol_le_of_exact`,
  `Papers.arxiv_2508_20872.norm_ikmV_succ_sub_auxSol_le_of_exact`,
  `Papers.arxiv_2508_20872.norm_ikmZ_sub_auxSol_le_of_inexact`,
  `Papers.arxiv_2508_20872.norm_ikmV_succ_sub_auxSol_le_of_inexact`,
  `Papers.arxiv_2508_20872.norm_ikmZ_stopping_le`,
  `Papers.arxiv_2508_20872.norm_ikmV_succ_stopping_le`.
- `Papers.arxiv_2508_20872.ikmOuterW`, `Papers.arxiv_2508_20872.ikmOuterW_zero`,
  `Papers.arxiv_2508_20872.ikmOuterW_succ`,
  `Papers.arxiv_2508_20872.norm_ikmOuterW_succ_sub_auxSol_le`.

## Source correspondence

Anchored to `root.tex` (`arXiv:2508.20872`, Section 3):
- `\label{eq:FB}`, Algorithm 1 lines (1)–(3): `ikmInnerPair`, `ikmV`, `ikmZ`.
- `\label{eq:stopping}`: `ikmStoppingTime` and its characterization lemmas.
- Section 3.2 ("General Stopping Time"): `norm_ikmZ_sub_auxSol_le_of_exact`,
  `norm_ikmV_succ_sub_auxSol_le_of_exact`.
- Section 3.3 ("The outer loop"), Algorithm 1
  lines (4)–(5): `norm_ikmZ_sub_auxSol_le_of_inexact`, `norm_ikmZ_stopping_le`,
  `norm_ikmV_succ_stopping_le`, `ikmOuterW`, `norm_ikmOuterW_succ_sub_auxSol_le`.
-/

@[expose] public section

open MonotoneOperator Set
open scoped NNReal

namespace Papers.arxiv_2508_20872

section InnerLoop

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Auxiliary state pair `(v^k, v^{k+1})` generating the inexact inertial-relaxed forward-backward
inner loop `IKM`:
- $z^k = v^k + \tau_k(v^k - v^{k-1})$
- $v^{k+1} = (1 - \theta_k) z^k + \theta_k (T_{\gamma_k}(z^k) + \delta_k)$. -/
noncomputable def ikmInnerPair (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) : ℕ → H × H
  | 0 => (v₀, v₁)
  | k + 1 =>
    let p := ikmInnerPair A F G α β w γ τ θ δ v₀ v₁ k
    let z := p.2 + τ (k + 1) • (p.2 - p.1)
    let v_next := (1 - θ (k + 1)) • z +
      θ (k + 1) • (fbStep A F G α β (γ (k + 1)) w z + δ (k + 1))
    (p.2, v_next)

/-- Definitional unfolding of `ikmInnerPair`. -/
theorem ikmInnerPair_def (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) :
    ikmInnerPair A F G α β w γ τ θ δ v₀ v₁ =
      Nat.rec (v₀, v₁) fun k p ↦
        let z := p.2 + τ (k + 1) • (p.2 - p.1)
        (p.2, (1 - θ (k + 1)) • z +
          θ (k + 1) • (fbStep A F G α β (γ (k + 1)) w z + δ (k + 1))) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [ikmInnerPair, ih]

/-- Primary iterate sequence $(v^k)_{k \in \mathbb{N}}$ of the `IKM` inner loop. -/
noncomputable def ikmV (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (k : ℕ) : H :=
  (ikmInnerPair A F G α β w γ τ θ δ v₀ v₁ k).1

/-- Definitional unfolding of `ikmV`. -/
theorem ikmV_def (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (k : ℕ) :
    ikmV A F G α β w γ τ θ δ v₀ v₁ k =
      (ikmInnerPair A F G α β w γ τ θ δ v₀ v₁ k).1 := rfl

/-- Initial value `v^0 = v₀` of `ikmV`. -/
@[simp, grind =]
theorem ikmV_zero (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) :
    ikmV A F G α β w γ τ θ δ v₀ v₁ 0 = v₀ := rfl

/-- Initial value `v^1 = v₁` of `ikmV`. -/
@[simp, grind =]
theorem ikmV_one (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) :
    ikmV A F G α β w γ τ θ δ v₀ v₁ 1 = v₁ := rfl

/-- Relation `v^{k+1} = (ikmInnerPair ... k).2` for all `k : ℕ`. -/
theorem ikmV_succ (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (k : ℕ) :
    ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) =
      (ikmInnerPair A F G α β w γ τ θ δ v₀ v₁ k).2 := rfl

/-- Extrapolated sequence $z^k = v^k + \tau_k(v^k - v^{k-1})$ of the `IKM` inner loop. -/
noncomputable def ikmZ (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (k : ℕ) : H :=
  ikmV A F G α β w γ τ θ δ v₀ v₁ k +
    τ k • (ikmV A F G α β w γ τ θ δ v₀ v₁ k - ikmV A F G α β w γ τ θ δ v₀ v₁ (k - 1))

/-- Definitional unfolding of `ikmZ`. -/
theorem ikmZ_def (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (k : ℕ) :
    ikmZ A F G α β w γ τ θ δ v₀ v₁ k =
      ikmV A F G α β w γ τ θ δ v₀ v₁ k +
        τ k • (ikmV A F G α β w γ τ θ δ v₀ v₁ k - ikmV A F G α β w γ τ θ δ v₀ v₁ (k - 1)) := rfl

/-- Extrapolation step $z^{k+1} = v^{k+1} + \tau_{k+1}(v^{k+1} - v^k)$ for all
$k \in \mathbb{N}$. -/
@[simp, grind =]
theorem ikmZ_succ (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (k : ℕ) :
    ikmZ A F G α β w γ τ θ δ v₀ v₁ (k + 1) =
      ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) +
        τ (k + 1) • (ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) -
          ikmV A F G α β w γ τ θ δ v₀ v₁ k) := rfl

/-- Relaxation update
$v^{k+2} = (1 - \theta_{k+1}) z^{k+1} + \theta_{k+1}(T_{\gamma_{k+1}}(z^{k+1}) + \delta_{k+1})$
for all $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem ikmV_succ_succ (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (k : ℕ) :
    ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 2) =
      (1 - θ (k + 1)) • ikmZ A F G α β w γ τ θ δ v₀ v₁ (k + 1) +
        θ (k + 1) • (fbStep A F G α β (γ (k + 1)) w
          (ikmZ A F G α β w γ τ θ δ v₀ v₁ (k + 1)) + δ (k + 1)) := rfl

/-- Extrapolation identity $z^k = v^k + \tau_k(v^k - v^{k-1})$ for all $k \ge 1$. -/
theorem ikmZ_eq_of_one_le (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) {k : ℕ} (hk : 1 ≤ k) :
    ikmZ A F G α β w γ τ θ δ v₀ v₁ k =
      ikmV A F G α β w γ τ θ δ v₀ v₁ k +
        τ k • (ikmV A F G α β w γ τ θ δ v₀ v₁ k -
          ikmV A F G α β w γ τ θ δ v₀ v₁ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Relaxation update $v^{k+1} = (1 - \theta_k) z^k + \theta_k(T_{\gamma_k}(z^k) + \delta_k)$
for all $k \ge 1$. -/
theorem ikmV_succ_eq_of_one_le (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) {k : ℕ} (hk : 1 ≤ k) :
    ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) =
      (1 - θ k) • ikmZ A F G α β w γ τ θ δ v₀ v₁ k +
        θ k • (fbStep A F G α β (γ k) w (ikmZ A F G α β w γ τ θ δ v₀ v₁ k) + δ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Difference identity $v^{k+1} - z^k = \theta_k(T_{\gamma_k}(z^k) + \delta_k - z^k)$ for
all $k \ge 1$. -/
theorem ikmV_succ_sub_ikmZ_eq (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) {k : ℕ} (hk : 1 ≤ k) :
    ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - ikmZ A F G α β w γ τ θ δ v₀ v₁ k =
      θ k • (fbStep A F G α β (γ k) w (ikmZ A F G α β w γ τ θ δ v₀ v₁ k) + δ k -
        ikmZ A F G α β w γ τ θ δ v₀ v₁ k) := by
  rw [ikmV_succ_eq_of_one_le A F G α β w γ τ θ δ v₀ v₁ hk, sub_smul, one_smul, smul_sub]
  abel

/-- Forward-backward residual identity
$z^k - T_{\gamma_k}(z^k) = \theta_k^{-1}(z^k - v^{k+1}) + \delta_k$ for $k \ge 1$ and
$\theta_k \ne 0$. -/
theorem ikmZ_sub_fbStep_eq (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) {k : ℕ} (hk : 1 ≤ k) (hθ : θ k ≠ 0) :
    ikmZ A F G α β w γ τ θ δ v₀ v₁ k -
        fbStep A F G α β (γ k) w (ikmZ A F G α β w γ τ θ δ v₀ v₁ k) =
      (θ k)⁻¹ • (ikmZ A F G α β w γ τ θ δ v₀ v₁ k -
        ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1)) + δ k := by
  set z := ikmZ A F G α β w γ τ θ δ v₀ v₁ k
  set v_next := ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1)
  have hv : v_next - z = θ k • (fbStep A F G α β (γ k) w z + δ k - z) :=
    ikmV_succ_sub_ikmZ_eq A F G α β w γ τ θ δ v₀ v₁ hk
  have h1 : (θ k)⁻¹ • (v_next - z) = fbStep A F G α β (γ k) w z + δ k - z := by
    rw [hv, inv_smul_smul₀ hθ]
  have h2 : (θ k)⁻¹ • (z - v_next) = -((θ k)⁻¹ • (v_next - z)) := by
    rw [← smul_neg, neg_sub]
  rw [h2, h1]
  abel

/-- Operational inner-loop stopping time
$\mathbb{K}_{\alpha,\beta}(\varepsilon, w) = \inf\{k \ge 1 \mid \|v^{k+1} - z^k\| \le \varepsilon\}$
(defaulting to `0` when no index $k \ge 1$ satisfies the stopping condition). -/
noncomputable def ikmStoppingTime (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧
    ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - ikmZ A F G α β w γ τ θ δ v₀ v₁ k‖ ≤ ε}

/-- Definitional unfolding of `ikmStoppingTime`. -/
theorem ikmStoppingTime_def (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (ε : ℝ) :
    ikmStoppingTime A F G α β w γ τ θ δ v₀ v₁ ε =
      sInf {k : ℕ | 1 ≤ k ∧
        ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - ikmZ A F G α β w γ τ θ δ v₀ v₁ k‖ ≤ ε} := rfl

/-- Totalized-value guard: when the stopping set is empty, `ikmStoppingTime` returns `0`. -/
theorem ikmStoppingTime_eq_zero_of_not_exists (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (ε : ℝ)
    (h : ¬ ∃ k : ℕ, 1 ≤ k ∧
      ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - ikmZ A F G α β w γ τ θ δ v₀ v₁ k‖ ≤ ε) :
    ikmStoppingTime A F G α β w γ τ θ δ v₀ v₁ ε = 0 := by
  have hempty : {k : ℕ | 1 ≤ k ∧
      ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - ikmZ A F G α β w γ τ θ δ v₀ v₁ k‖ ≤ ε} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ h ⟨k, hk⟩
  rw [ikmStoppingTime_def, hempty, Nat.sInf_empty]

/-- Whenever the stopping set is nonempty, `ikmStoppingTime` is at least `1`. -/
theorem one_le_ikmStoppingTime_of_exists (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (ε : ℝ)
    (h : ∃ k : ℕ, 1 ≤ k ∧
      ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - ikmZ A F G α β w γ τ θ δ v₀ v₁ k‖ ≤ ε) :
    1 ≤ ikmStoppingTime A F G α β w γ τ θ δ v₀ v₁ ε :=
  (Nat.sInf_mem (show Set.Nonempty {k : ℕ | 1 ≤ k ∧
    ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - ikmZ A F G α β w γ τ θ δ v₀ v₁ k‖ ≤ ε} from h)).1

/-- Whenever the stopping set is nonempty, the stopping criterion holds at
$K = \mathbb{K}_{\alpha,\beta}(\varepsilon, w)$. -/
theorem norm_sub_le_of_exists_ikmStoppingTime (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (ε : ℝ)
    (h : ∃ k : ℕ, 1 ≤ k ∧
      ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - ikmZ A F G α β w γ τ θ δ v₀ v₁ k‖ ≤ ε) :
    ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (ikmStoppingTime A F G α β w γ τ θ δ v₀ v₁ ε + 1) -
      ikmZ A F G α β w γ τ θ δ v₀ v₁ (ikmStoppingTime A F G α β w γ τ θ δ v₀ v₁ ε)‖ ≤ ε :=
  (Nat.sInf_mem (show Set.Nonempty {k : ℕ | 1 ≤ k ∧
    ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - ikmZ A F G α β w γ τ θ δ v₀ v₁ k‖ ≤ ε} from h)).2

/-- Minimality of `ikmStoppingTime`: every index
$1 \le j < \mathbb{K}_{\alpha,\beta}(\varepsilon, w)$ strictly exceeds $\varepsilon$. -/
theorem lt_norm_sub_of_lt_ikmStoppingTime (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H)
    (γ τ θ : ℕ → ℝ) (δ : ℕ → H) (v₀ v₁ : H) (ε : ℝ) {j : ℕ} (hj1 : 1 ≤ j)
    (hjK : j < ikmStoppingTime A F G α β w γ τ θ δ v₀ v₁ ε) :
    ε < ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (j + 1) - ikmZ A F G α β w γ τ θ δ v₀ v₁ j‖ := by
  by_contra! hle
  exact (Nat.sInf_le (⟨hj1, hle⟩ : j ∈ {k : ℕ | 1 ≤ k ∧
    ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - ikmZ A F G α β w γ τ θ δ v₀ v₁ k‖ ≤ ε})).not_gt hjK

end InnerLoop

section StoppingBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **General exact stopping error bound on $z^k$**: in the exact inner loop ($\delta_k = 0$),
if $k \ge 1$, $\theta_k > 0$, $0 < \gamma_k < 2\alpha / L_{\alpha,\beta}^2$, and
$\|v^{k+1} - z^k\| \le \varepsilon$, then
$\|z^k - \bar{u}_{\alpha,\beta}(w)\| \le
\frac{\varepsilon}{\theta_k (1 - q(\alpha, L_{\alpha,\beta}, \gamma_k))}$. -/
theorem norm_ikmZ_sub_auxSol_le_of_exact {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H)
    {γ τ θ : ℕ → ℝ} {δ : ℕ → H} {v₀ v₁ : H} {k : ℕ} (hk : 1 ≤ k)
    (hδ : δ k = 0) (hθ : 0 < θ k) (hγ_pos : 0 < γ k)
    (hγ_lt : γ k * tikhonovLip L_F L_G α β ^ 2 < 2 * α) {ε : ℝ}
    (hstop : ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) -
      ikmZ A F G α β w γ τ θ δ v₀ v₁ k‖ ≤ ε) :
    ‖ikmZ A F G α β w γ τ θ δ v₀ v₁ k - auxSol A F G α β w‖ ≤
      ε / (θ k * (1 - fbContractionRate α (tikhonovLip L_F L_G α β) (γ k))) := by
  set z := ikmZ A F G α β w γ τ θ δ v₀ v₁ k
  set v_next := ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1)
  set u_bar := auxSol A F G α β w
  set L := tikhonovLip L_F L_G α β
  set q := fbContractionRate α L (γ k)
  have hres_eq : z - fbStep A F G α β (γ k) w z = (θ k)⁻¹ • (z - v_next) := by
    rw [ikmZ_sub_fbStep_eq A F G α β w γ τ θ δ v₀ v₁ hk hθ.ne', hδ, add_zero]
  have hres_norm : ‖z - fbStep A F G α β (γ k) w z‖ ≤ ε / θ k := by
    rw [hres_eq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hθ).le, inv_mul_eq_div,
      norm_sub_rev]
    exact div_le_div_of_nonneg_right hstop hθ.le
  have hfix : fbStep A F G α β (γ k) w u_bar = u_bar :=
    fbStep_auxSol_eq hA hF_mono hF_lip hG_mono hG_lip hα hβ hγ_pos w
  have hcontr : ‖fbStep A F G α β (γ k) w z - u_bar‖ ≤ q * ‖z - u_bar‖ := by
    conv_lhs => rw [← hfix]
    exact norm_fbStep_sub_le hA hF_mono hF_lip hG_mono hG_lip hα hβ hγ_pos w z u_bar
  have htri : ‖z - u_bar‖ ≤ ε / θ k + q * ‖z - u_bar‖ := by
    calc ‖z - u_bar‖ = ‖(z - fbStep A F G α β (γ k) w z) +
          (fbStep A F G α β (γ k) w z - u_bar)‖ := by abel_nf
      _ ≤ ‖z - fbStep A F G α β (γ k) w z‖ + ‖fbStep A F G α β (γ k) w z - u_bar‖ :=
          norm_add_le _ _
      _ ≤ ε / θ k + q * ‖z - u_bar‖ := add_le_add hres_norm hcontr
  have hq_lt : q < 1 := fbContractionRate_lt_one hα.le (le_tikhonovLip L_F L_G α hβ) hγ_pos hγ_lt
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hmul : (1 - q) * ‖z - u_bar‖ ≤ ε / θ k := by linarith
  have hdiv : ‖z - u_bar‖ ≤ (ε / θ k) / (1 - q) := (le_div_iff₀' h1mq_pos).mpr hmul
  rwa [div_div] at hdiv

/-- **General exact stopping error bound on $v^{k+1}$**: under the assumptions of
`norm_ikmZ_sub_auxSol_le_of_exact`,
$\|v^{k+1} - \bar{u}_{\alpha,\beta}(w)\| \le
\left(1 + \frac{1}{\theta_k(1 - q(\alpha, L_{\alpha,\beta}, \gamma_k))}\right)\varepsilon$. -/
theorem norm_ikmV_succ_sub_auxSol_le_of_exact {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H)
    {γ τ θ : ℕ → ℝ} {δ : ℕ → H} {v₀ v₁ : H} {k : ℕ} (hk : 1 ≤ k)
    (hδ : δ k = 0) (hθ : 0 < θ k) (hγ_pos : 0 < γ k)
    (hγ_lt : γ k * tikhonovLip L_F L_G α β ^ 2 < 2 * α) {ε : ℝ}
    (hstop : ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) -
      ikmZ A F G α β w γ τ θ δ v₀ v₁ k‖ ≤ ε) :
    ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - auxSol A F G α β w‖ ≤
      ε + ε / (θ k * (1 - fbContractionRate α (tikhonovLip L_F L_G α β) (γ k))) := by
  have hz := norm_ikmZ_sub_auxSol_le_of_exact hA hF_mono hF_lip hG_mono hG_lip hα hβ w
    hk hδ hθ hγ_pos hγ_lt hstop
  calc ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - auxSol A F G α β w‖
      = ‖(ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - ikmZ A F G α β w γ τ θ δ v₀ v₁ k) +
          (ikmZ A F G α β w γ τ θ δ v₀ v₁ k - auxSol A F G α β w)‖ := by abel_nf
    _ ≤ ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - ikmZ A F G α β w γ τ θ δ v₀ v₁ k‖ +
          ‖ikmZ A F G α β w γ τ θ δ v₀ v₁ k - auxSol A F G α β w‖ := norm_add_le _ _
    _ ≤ ε + ε / (θ k * (1 - fbContractionRate α (tikhonovLip L_F L_G α β) (γ k))) :=
        add_le_add hstop hz

/-- **Inexact step-$k$ error bound on $z^k$**: when the inner loop uses constant step size
$\gamma_t > 0$ ($\gamma_k = \gamma_t$), for every $k \ge 1$ with $\theta_k > 0$,
$$\|z^k - \bar{u}_{\alpha,\beta_t}(w)\| \le
\frac{1 + \gamma_t L_{\alpha,\beta_t}}{\alpha \theta_k \gamma_t}
\left(\|v^{k+1} - z^k\| + \theta_k \|\delta_k\|\right).$$ -/
theorem norm_ikmZ_sub_auxSol_le_of_inexact {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β_t γ_t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β_t)
    (hγ : 0 < γ_t) (w : H) {τ θ : ℕ → ℝ} {δ : ℕ → H} {v₀ v₁ : H} {k : ℕ}
    (hk : 1 ≤ k) (hθ : 0 < θ k) :
    ‖ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k - auxSol A F G α β_t w‖ ≤
      ((1 + γ_t * tikhonovLip L_F L_G α β_t) / (α * θ k * γ_t)) *
        (‖ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) -
          ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k‖ + θ k * ‖δ k‖) := by
  set z := ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k
  set v_next := ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1)
  set L := tikhonovLip L_F L_G α β_t
  have hmerit_bound : ‖fbMerit A F G α β_t γ_t w z‖ ≤
      (1 / (θ k * γ_t)) * (‖v_next - z‖ + θ k * ‖δ k‖) := by
    rw [fbMerit_apply,
      ikmZ_sub_fbStep_eq A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ hk hθ.ne',
      smul_add, smul_smul]
    have h1 : ‖(γ_t⁻¹ * (θ k)⁻¹) • (z - v_next)‖ = (γ_t⁻¹ * (θ k)⁻¹) * ‖v_next - z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_pos.mpr hγ).le (inv_pos.mpr hθ).le),
        norm_sub_rev]
    have h2 : ‖γ_t⁻¹ • δ k‖ = γ_t⁻¹ * ‖δ k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hγ).le]
    have h3 : (γ_t⁻¹ * (θ k)⁻¹) * ‖v_next - z‖ + γ_t⁻¹ * ‖δ k‖ =
        (1 / (θ k * γ_t)) * (‖v_next - z‖ + θ k * ‖δ k‖) := by
      field_simp [hγ.ne', hθ.ne']
    calc ‖(γ_t⁻¹ * (θ k)⁻¹) • (z - v_next) + γ_t⁻¹ • δ k‖
        ≤ ‖(γ_t⁻¹ * (θ k)⁻¹) • (z - v_next)‖ + ‖γ_t⁻¹ • δ k‖ := norm_add_le _ _
      _ = (γ_t⁻¹ * (θ k)⁻¹) * ‖v_next - z‖ + γ_t⁻¹ * ‖δ k‖ := by rw [h1, h2]
      _ = (1 / (θ k * γ_t)) * (‖v_next - z‖ + θ k * ‖δ k‖) := h3
  have hgrad := norm_sub_auxSol_le_mul_fbMerit hA hF_mono hF_lip hG_mono hG_lip hα hβ hγ z w
  have hpref_nn : 0 ≤ (1 + γ_t * L) / α := by
    have := tikhonovLip_pos L_F L_G hα hβ
    positivity
  calc ‖z - auxSol A F G α β_t w‖
      ≤ ((1 + γ_t * L) / α) * ‖fbMerit A F G α β_t γ_t w z‖ := hgrad
    _ ≤ ((1 + γ_t * L) / α) * ((1 / (θ k * γ_t)) * (‖v_next - z‖ + θ k * ‖δ k‖)) :=
        mul_le_mul_of_nonneg_left hmerit_bound hpref_nn
    _ = ((1 + γ_t * L) / (α * θ k * γ_t)) * (‖v_next - z‖ + θ k * ‖δ k‖) := by
        ring

/-- **Inexact step-$k$ error bound on $v^{k+1}$**: under the assumptions of
`norm_ikmZ_sub_auxSol_le_of_inexact`,
$$\|v^{k+1} - \bar{u}_{\alpha,\beta_t}(w)\| \le \|v^{k+1} - z^k\| +
\frac{1 + \gamma_t L_{\alpha,\beta_t}}{\alpha \theta_k \gamma_t}
\left(\|v^{k+1} - z^k\| + \theta_k \|\delta_k\|\right).$$ -/
theorem norm_ikmV_succ_sub_auxSol_le_of_inexact {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β_t γ_t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β_t)
    (hγ : 0 < γ_t) (w : H) {τ θ : ℕ → ℝ} {δ : ℕ → H} {v₀ v₁ : H} {k : ℕ}
    (hk : 1 ≤ k) (hθ : 0 < θ k) :
    ‖ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) - auxSol A F G α β_t w‖ ≤
      ‖ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) -
        ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k‖ +
      ((1 + γ_t * tikhonovLip L_F L_G α β_t) / (α * θ k * γ_t)) *
        (‖ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) -
          ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k‖ + θ k * ‖δ k‖) := by
  have hz := norm_ikmZ_sub_auxSol_le_of_inexact hA hF_mono hF_lip hG_mono hG_lip hα hβ hγ w
    (τ := τ) (θ := θ) (δ := δ) (v₀ := v₀) (v₁ := v₁) hk hθ
  calc ‖ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) - auxSol A F G α β_t w‖
      = ‖(ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) -
            ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k) +
          (ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k - auxSol A F G α β_t w)‖ := by abel_nf
    _ ≤ ‖ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) -
            ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k‖ +
          ‖ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k - auxSol A F G α β_t w‖ :=
        norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl hz

/-- **Inexact stopping error bound on $z^k$ under bounded relative perturbations**: if
$0 < \underline{\theta} \le \theta_k \le \bar{\theta}$, $\|\delta_k\| \le D \varepsilon_t$, and
$\|v^{k+1} - z^k\| \le \varepsilon_t$, then
$$\|z^k - \bar{u}_{\alpha,\beta_t}(w)\| \le
\frac{(1 + \bar{\theta} D)(1 + \gamma_t L_{\alpha,\beta_t})}{\alpha \underline{\theta} \gamma_t}
\varepsilon_t.$$ -/
theorem norm_ikmZ_stopping_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β_t γ_t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β_t)
    (hγ : 0 < γ_t) (w : H) {τ θ : ℕ → ℝ} {δ : ℕ → H} {v₀ v₁ : H} {k : ℕ}
    (hk : 1 ≤ k) {θ_low θ_high D ε_t : ℝ} (hθ_low_pos : 0 < θ_low)
    (hθ_low : θ_low ≤ θ k) (hθ_high : θ k ≤ θ_high)
    (hδ_le : ‖δ k‖ ≤ D * ε_t)
    (hstop : ‖ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) -
      ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k‖ ≤ ε_t) :
    ‖ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k - auxSol A F G α β_t w‖ ≤
      (((1 + θ_high * D) * (1 + γ_t * tikhonovLip L_F L_G α β_t)) /
        (α * θ_low * γ_t)) * ε_t := by
  have hθ_pos : 0 < θ k := hθ_low_pos.trans_le hθ_low
  have hinexact :=
    norm_ikmZ_sub_auxSol_le_of_inexact hA hF_mono hF_lip hG_mono hG_lip hα hβ hγ w
      (τ := τ) (θ := θ) (δ := δ) (v₀ := v₀) (v₁ := v₁) hk hθ_pos
  set L := tikhonovLip L_F L_G α β_t
  have hL_pos : 0 < L := tikhonovLip_pos L_F L_G hα hβ
  have hθ_high_nn : 0 ≤ θ_high := hθ_pos.le.trans hθ_high
  have herr_sum : ‖ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) -
      ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k‖ + θ k * ‖δ k‖ ≤
      (1 + θ_high * D) * ε_t := by
    have h1 : θ k * ‖δ k‖ ≤ θ_high * (D * ε_t) :=
      mul_le_mul hθ_high hδ_le (norm_nonneg _) hθ_high_nn
    linarith
  have hcoef_le : (1 + γ_t * L) / (α * θ k * γ_t) ≤ (1 + γ_t * L) / (α * θ_low * γ_t) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_low hα.le) hγ.le
  have hsum_nn : 0 ≤ ‖ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) -
      ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k‖ + θ k * ‖δ k‖ := by positivity
  calc ‖ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k - auxSol A F G α β_t w‖
      ≤ ((1 + γ_t * L) / (α * θ k * γ_t)) *
          (‖ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) -
            ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k‖ + θ k * ‖δ k‖) := hinexact
    _ ≤ ((1 + γ_t * L) / (α * θ_low * γ_t)) * ((1 + θ_high * D) * ε_t) :=
        mul_le_mul hcoef_le herr_sum hsum_nn (by positivity)
    _ = (((1 + θ_high * D) * (1 + γ_t * L)) / (α * θ_low * γ_t)) * ε_t := by ring

/-- **Inexact stopping error bound on $v^{k+1}$ under bounded relative perturbations**: under the
assumptions of `norm_ikmZ_stopping_le`,
$$\|v^{k+1} - \bar{u}_{\alpha,\beta_t}(w)\| \le
\left(1 + \frac{(1 + \bar{\theta} D)(1 + \gamma_t L_{\alpha,\beta_t})}
{\alpha \underline{\theta} \gamma_t}\right) \varepsilon_t.$$ -/
theorem norm_ikmV_succ_stopping_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β_t γ_t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β_t)
    (hγ : 0 < γ_t) (w : H) {τ θ : ℕ → ℝ} {δ : ℕ → H} {v₀ v₁ : H} {k : ℕ}
    (hk : 1 ≤ k) {θ_low θ_high D ε_t : ℝ} (hθ_low_pos : 0 < θ_low)
    (hθ_low : θ_low ≤ θ k) (hθ_high : θ k ≤ θ_high)
    (hδ_le : ‖δ k‖ ≤ D * ε_t)
    (hstop : ‖ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) -
      ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k‖ ≤ ε_t) :
    ‖ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) - auxSol A F G α β_t w‖ ≤
      (1 + ((1 + θ_high * D) * (1 + γ_t * tikhonovLip L_F L_G α β_t)) /
        (α * θ_low * γ_t)) * ε_t := by
  have hz := norm_ikmZ_stopping_le hA hF_mono hF_lip hG_mono hG_lip hα hβ hγ w hk
    hθ_low_pos hθ_low hθ_high hδ_le hstop
  calc ‖ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) - auxSol A F G α β_t w‖
      = ‖(ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) -
            ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k) +
          (ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k - auxSol A F G α β_t w)‖ := by abel_nf
    _ ≤ ‖ikmV A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ (k + 1) -
            ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k‖ +
          ‖ikmZ A F G α β_t w (fun _ ↦ γ_t) τ θ δ v₀ v₁ k - auxSol A F G α β_t w‖ :=
        norm_add_le _ _
    _ ≤ ε_t + (((1 + θ_high * D) * (1 + γ_t * tikhonovLip L_F L_G α β_t)) /
          (α * θ_low * γ_t)) * ε_t := add_le_add hstop hz
    _ = (1 + ((1 + θ_high * D) * (1 + γ_t * tikhonovLip L_F L_G α β_t)) /
          (α * θ_low * γ_t)) * ε_t := by ring

end StoppingBounds

section OuterLoop

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Outer-loop sequence $(w^t)_{t \in \mathbb{N}}$ of Algorithm 1 (`IKM`), initializing each inner
loop with $v^0 = v^1 = w^t$ and updating
$w^{t+1} = v^{\mathbb{K}_{\alpha,\beta_t}(\varepsilon_t, w^t) + 1}$. -/
noncomputable def ikmOuterW (A : H → Set H) (F G : H → H) (α : ℝ)
    (β ε : ℕ → ℝ) (γ τ θ : ℕ → ℕ → ℝ) (δ : ℕ → ℕ → H) (w₀ : H) : ℕ → H
  | 0 => w₀
  | t + 1 =>
    let wt := ikmOuterW A F G α β ε γ τ θ δ w₀ t
    let K := ikmStoppingTime A F G α (β t) wt (γ t) (τ t) (θ t) (δ t) wt wt (ε t)
    ikmV A F G α (β t) wt (γ t) (τ t) (θ t) (δ t) wt wt (K + 1)

/-- Definitional unfolding of `ikmOuterW`. -/
theorem ikmOuterW_def (A : H → Set H) (F G : H → H) (α : ℝ)
    (β ε : ℕ → ℝ) (γ τ θ : ℕ → ℕ → ℝ) (δ : ℕ → ℕ → H) (w₀ : H) :
    ikmOuterW A F G α β ε γ τ θ δ w₀ =
      Nat.rec w₀ fun t wt ↦
        let K := ikmStoppingTime A F G α (β t) wt (γ t) (τ t) (θ t) (δ t) wt wt (ε t)
        ikmV A F G α (β t) wt (γ t) (τ t) (θ t) (δ t) wt wt (K + 1) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [ikmOuterW, ih]

/-- Initial anchor `w^0 = w₀` of `ikmOuterW`. -/
@[simp, grind =]
theorem ikmOuterW_zero (A : H → Set H) (F G : H → H) (α : ℝ)
    (β ε : ℕ → ℝ) (γ τ θ : ℕ → ℕ → ℝ) (δ : ℕ → ℕ → H) (w₀ : H) :
    ikmOuterW A F G α β ε γ τ θ δ w₀ 0 = w₀ := rfl

/-- Outer-loop update
$w^{t+1} = v^{\mathbb{K}_{\alpha,\beta_t}(\varepsilon_t, w^t) + 1}$ for all $t \in \mathbb{N}$. -/
@[simp, grind =]
theorem ikmOuterW_succ (A : H → Set H) (F G : H → H) (α : ℝ)
    (β ε : ℕ → ℝ) (γ τ θ : ℕ → ℕ → ℝ) (δ : ℕ → ℕ → H) (w₀ : H) (t : ℕ) :
    ikmOuterW A F G α β ε γ τ θ δ w₀ (t + 1) =
      ikmV A F G α (β t) (ikmOuterW A F G α β ε γ τ θ δ w₀ t) (γ t) (τ t) (θ t) (δ t)
        (ikmOuterW A F G α β ε γ τ θ δ w₀ t) (ikmOuterW A F G α β ε γ τ θ δ w₀ t)
        (ikmStoppingTime A F G α (β t) (ikmOuterW A F G α β ε γ τ θ δ w₀ t)
          (γ t) (τ t) (θ t) (δ t)
          (ikmOuterW A F G α β ε γ τ θ δ w₀ t) (ikmOuterW A F G α β ε γ τ θ δ w₀ t) (ε t) + 1) :=
  rfl

/-- **Outer-loop approximate auxiliary optimality at step $t$**: when the inner loop at outer step
$t$ uses constant step size $\gamma_t > 0$ and terminates finitely under bounded relative
perturbations, $w^{t+1}$ satisfies $\|w^{t+1} - \bar{u}_{\alpha,\beta_t}(w^t)\| \le \mathtt{e}_t$
with
$$\mathtt{e}_t =
\left(1 + \frac{(1 + \bar{\theta} D)(1 + \gamma_t L_{\alpha,\beta_t})}
{\alpha \underline{\theta} \gamma_t}\right)\varepsilon_t.$$ -/
theorem norm_ikmOuterW_succ_sub_auxSol_le [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {F G : H → H} {L_F L_G : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith L_F F)
    (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith L_G G)
    {α : ℝ} (hα : 0 < α) {β ε γ_out : ℕ → ℝ} {τ θ : ℕ → ℕ → ℝ} {δ : ℕ → ℕ → H}
    (w₀ : H) (t : ℕ) (hβ : 0 ≤ β t) (hγ : 0 < γ_out t)
    {θ_low θ_high D : ℝ} (hθ_low_pos : 0 < θ_low)
    (hθ_low : ∀ k, θ_low ≤ θ t k) (hθ_high : ∀ k, θ t k ≤ θ_high)
    (hδ_le : ∀ k, ‖δ t k‖ ≤ D * ε t)
    (hstop : ∃ k : ℕ, 1 ≤ k ∧
      ‖ikmV A F G α (β t) (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (fun _ ↦ γ_out t) (τ t) (θ t) (δ t)
          (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t) (k + 1) -
        ikmZ A F G α (β t) (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (fun _ ↦ γ_out t) (τ t) (θ t) (δ t)
          (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t) k‖ ≤ ε t) :
    ‖ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ (t + 1) -
        auxSol A F G α (β t) (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t)‖ ≤
      (1 + ((1 + θ_high * D) * (1 + γ_out t * tikhonovLip L_F L_G α (β t))) /
        (α * θ_low * γ_out t)) * ε t := by
  set wt := ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t
  set K := ikmStoppingTime A F G α (β t) wt (fun _ ↦ γ_out t) (τ t) (θ t) (δ t) wt wt (ε t)
  have hK1 : 1 ≤ K :=
    one_le_ikmStoppingTime_of_exists A F G α (β t) wt (fun _ ↦ γ_out t)
      (τ t) (θ t) (δ t) wt wt (ε t) hstop
  have hKstop : ‖ikmV A F G α (β t) wt (fun _ ↦ γ_out t) (τ t) (θ t) (δ t) wt wt (K + 1) -
      ikmZ A F G α (β t) wt (fun _ ↦ γ_out t) (τ t) (θ t) (δ t) wt wt K‖ ≤ ε t :=
    norm_sub_le_of_exists_ikmStoppingTime A F G α (β t) wt (fun _ ↦ γ_out t)
      (τ t) (θ t) (δ t) wt wt (ε t) hstop
  rw [ikmOuterW_succ]
  exact norm_ikmV_succ_stopping_le hA hF_mono hF_lip hG_mono hG_lip hα hβ hγ wt hK1
    hθ_low_pos (hθ_low K) (hθ_high K) (hδ_le K) hKstop

end OuterLoop

end Papers.arxiv_2508_20872
