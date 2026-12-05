module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Leplaideur, "On the speed of
   convergence of the pressure function at zero temperature", arXiv:2501.10932,
   https://arxiv.org/abs/2501.10932. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10932.Defs

/-!
# Properties of the Mañé Potential (`arXiv:2501.10932`)

Formalizes the first half of Section 2.1 of Leplaideur (`arXiv:2501.10932`, lines 418–499):
- Monotonicity and nonpositivity of $S^\varepsilon$ and $S$, and Birkhoff-sum distortion bounds.
- Lemma `lem-techmane` (`manePotential_ge_of_frequently`, `manePotential_ge_of_tendsto`).
- Lemma `lemaManebon` (`manePotential_add_le`, `exists_return_orbit_of_mem_aubrySet`,
  `manePotential_ne_bot_of_mem_aubrySet`, `exists_lower_bound_manePotential_of_mem_aubrySet`,
  `lipschitz_manePotential_of_mem_aubrySet`, `manePotential_eq_of_aubryRel`,
  `manePotential_eq_right_of_aubryRel`, `manePotential_eq_of_shift`).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_10932

section BasicBounds

variable {ι : Type*}

private lemma withBot_real_sInf_empty : sInf (∅ : Set (WithBot ℝ)) = (0 : WithBot ℝ) := by
  rw [WithBot.sInf_eq (by simp) (by simp)]; simp

private lemma bddAbove_manePotentialEps_z {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : ∀ x, A x ≤ 0)
    (ε : ℝ) (x y : Dynamics.OneSidedMarkovSpace T) (n : ℕ) :
    BddAbove (Set.range fun z : Dynamics.OneSidedMarkovSpace T ↦
      ⨆ (_ : (Dynamics.oneSidedMarkovShift T)^[n] z = y) (_ : sftDist x z < ε),
      ((birkhoffSum (Dynamics.oneSidedMarkovShift T) A n z : ℝ) : WithBot ℝ)) :=
  ⟨(0 : WithBot ℝ), by rintro _ ⟨z, rfl⟩; refine ciSup_le' fun _ ↦ ciSup_le' fun _ ↦
    WithBot.coe_le_coe.mpr (Finset.sum_nonpos fun k _ ↦ hA _)⟩

private lemma bddAbove_manePotentialEps_range {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : ∀ x, A x ≤ 0)
    (ε : ℝ) (x y : Dynamics.OneSidedMarkovSpace T) :
    BddAbove (Set.range fun n : ℕ ↦ ⨆ (_ : 1 ≤ n) (z : Dynamics.OneSidedMarkovSpace T)
      (_ : (Dynamics.oneSidedMarkovShift T)^[n] z = y) (_ : sftDist x z < ε),
      ((birkhoffSum (Dynamics.oneSidedMarkovShift T) A n z : ℝ) : WithBot ℝ)) :=
  ⟨(0 : WithBot ℝ), fun _ ⟨_, hn⟩ ↦ hn ▸ ciSup_le' fun _ ↦ ciSup_le' fun _ ↦
    ciSup_le' fun _ ↦ ciSup_le' fun _ ↦
    WithBot.coe_le_coe.mpr (Finset.sum_nonpos fun _ _ ↦ hA _)⟩

/-- Lower-bound approximation for `manePotentialEps` from $\eta$-slack bounds. -/
lemma manePotentialEps_le_coe_of_forall_pos {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} {ε : ℝ}
    {x y : Dynamics.OneSidedMarkovSpace T} {c : ℝ}
    (hstep : ∀ η : ℝ, 0 < η → ((c - η : ℝ) : WithBot ℝ) ≤ manePotentialEps T A ε x y) :
    (c : WithBot ℝ) ≤ manePotentialEps T A ε x y := by
  cases hval : manePotentialEps T A ε x y with
  | bot => have h1 := hstep 1 zero_lt_one; rw [hval] at h1; exact absurd h1 (by simp)
  | coe r =>
    refine WithBot.coe_le_coe.mpr (le_of_forall_pos_le_add fun η hη ↦ ?_)
    have h2 := hstep η hη; rw [hval, WithBot.coe_le_coe] at h2; linarith

/-- Monotonicity of $\varepsilon \mapsto S^\varepsilon(x, y)$. -/
lemma manePotentialEps_mono {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : ∀ x, A x ≤ 0) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x y : Dynamics.OneSidedMarkovSpace T) :
    manePotentialEps T A ε₁ x y ≤ manePotentialEps T A ε₂ x y := by
  rw [manePotentialEps_def, manePotentialEps_def]
  refine ciSup_le' fun n ↦ ciSup_le' fun hn ↦ ciSup_le' fun z ↦
    ciSup_le' fun hz ↦ ciSup_le' fun hlt ↦ ?_
  refine (le_ciSup (bddAbove_manePotentialEps_range hA ε₂ x y) n).trans' ?_
  rw [ciSup_pos hn]
  refine (le_ciSup (bddAbove_manePotentialEps_z hA ε₂ x y n) z).trans' ?_
  rw [ciSup_pos hz, ciSup_pos (hlt.trans_le hε)]

/-- For every $\varepsilon > 0$, $S(x, y) \le S^\varepsilon(x, y)$. -/
lemma manePotential_le_manePotentialEps (T : ι → ι → Prop)
    (A : Dynamics.OneSidedMarkovSpace T → ℝ) {ε : ℝ} (hε : 0 < ε)
    (x y : Dynamics.OneSidedMarkovSpace T) :
    manePotential T A x y ≤ manePotentialEps T A ε x y := by
  rw [manePotential_def]
  exact (ciInf_le' (fun ε' : ℝ ↦ ⨅ (_ : 0 < ε'), manePotentialEps T A ε' x y) ε).trans
    (by rw [ciInf_pos hε])

/-- Characterization of `(c : WithBot ℝ) ≤ manePotential T A x y` for $c \le 0$. -/
lemma le_manePotential_iff_of_nonpos {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    {x y : Dynamics.OneSidedMarkovSpace T} {c : WithBot ℝ} (hc : c ≤ (0 : WithBot ℝ)) :
    c ≤ manePotential T A x y ↔ ∀ ε : ℝ, 0 < ε → c ≤ manePotentialEps T A ε x y := by
  refine ⟨fun h ε hε ↦ h.trans (manePotential_le_manePotentialEps T A hε x y), fun h ↦ ?_⟩
  rw [manePotential_def]
  refine le_ciInf fun ε ↦ ?_
  by_cases hε : 0 < ε
  · rw [ciInf_pos hε]; exact h ε hε
  · rw [iInf, Set.range_eq_empty_iff.mpr ⟨fun h ↦ hε h⟩, withBot_real_sInf_empty]; exact hc

/-- Every admissible orbit segment $\sigma^n(z) = y$ with $n \ge 1$ and $d(x, z) < \varepsilon$
provides a lower bound $S_n(A)(z) \le S^\varepsilon(x, y)$ when $A \le 0$. -/
lemma birkhoffSum_le_manePotentialEps {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : ∀ x, A x ≤ 0)
    {ε : ℝ} {x y z : Dynamics.OneSidedMarkovSpace T}
    {n : ℕ} (hn : 1 ≤ n) (hshift : (Dynamics.oneSidedMarkovShift T)^[n] z = y)
    (hdist : sftDist x z < ε) :
    ((birkhoffSum (Dynamics.oneSidedMarkovShift T) A n z : ℝ) : WithBot ℝ) ≤
      manePotentialEps T A ε x y := by
  rw [manePotentialEps_def]
  refine (le_ciSup (bddAbove_manePotentialEps_range hA ε x y) n).trans' ?_
  rw [ciSup_pos hn]
  refine (le_ciSup (bddAbove_manePotentialEps_z hA ε x y n) z).trans' ?_
  rw [ciSup_pos hshift, ciSup_pos hdist]

/-- If $A \le 0$ everywhere, then $S^\varepsilon(x, y) \le 0$. -/
lemma manePotentialEps_nonpos {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : ∀ x, A x ≤ 0) (ε : ℝ) (x y : Dynamics.OneSidedMarkovSpace T) :
    manePotentialEps T A ε x y ≤ (0 : WithBot ℝ) := by
  rw [manePotentialEps_def]
  refine ciSup_le' fun n ↦ ciSup_le' fun _ ↦ ciSup_le' fun z ↦
    ciSup_le' fun _ ↦ ciSup_le' fun _ ↦ ?_
  exact WithBot.coe_le_coe.mpr (Finset.sum_nonpos fun k _ ↦ hA _)

/-- If $A \le 0$ everywhere, then $S(x, y) \le 0$. -/
lemma manePotential_nonpos {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : ∀ x, A x ≤ 0) (x y : Dynamics.OneSidedMarkovSpace T) :
    manePotential T A x y ≤ (0 : WithBot ℝ) :=
  (manePotential_le_manePotentialEps T A zero_lt_one x y).trans (manePotentialEps_nonpos hA 1 x y)

/-- If $A \le 0$ everywhere and $n \ge 1$, then $S_n(A)(z) \le A(z)$. -/
lemma birkhoffSum_le_apply_of_nonpos {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : ∀ x, A x ≤ 0)
    {n : ℕ} (hn : 1 ≤ n) (z : Dynamics.OneSidedMarkovSpace T) :
    birkhoffSum (Dynamics.oneSidedMarkovShift T) A n z ≤ A z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [birkhoffSum_succ']; simp only [birkhoffSum, Pi.add_apply, Function.comp_apply]
  linarith [Finset.sum_nonpos fun k (_ : k ∈ Finset.range m) ↦
    hA ((Dynamics.oneSidedMarkovShift T)^[k] (Dynamics.oneSidedMarkovShift T z))]

private lemma birkhoffSum_nat_add {α : Type*} (f : α → α) (g : α → ℝ) (m n : ℕ) (x : α) :
    birkhoffSum f g (m + n) x = birkhoffSum f g m x + birkhoffSum f g n (f^[m] x) := by
  simp only [birkhoffSum, Finset.sum_range_add]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm m k, Function.iterate_add_apply]

/-- Scaling bound $C d \le \eta$ from $d \le \eta / (C + 1)$. -/
lemma mul_le_of_le_div_add_one {C d η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (hd : d ≤ η / (C + 1)) : C * d ≤ η := by
  have h1 : C * d ≤ C * (η / (C + 1)) := mul_le_mul_of_nonneg_left hd hC
  have h2 : C * (η / (C + 1)) ≤ (C + 1) * (η / (C + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [mul_div_cancel₀ η (by linarith)] at h2; linarith

/-- Sum of two nonpositive elements in `WithBot ℝ` is nonpositive. -/
lemma withBot_add_nonpos {u v : WithBot ℝ}
    (hu : u ≤ (0 : WithBot ℝ)) (hv : v ≤ (0 : WithBot ℝ)) : u + v ≤ (0 : WithBot ℝ) := by
  cases u with | bot => simp | coe a =>
    cases v with | bot => simp | coe b =>
      rw [← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe]
      rw [← WithBot.coe_zero, WithBot.coe_le_coe] at hu hv; linarith

/-- If $u, v \le 0$ in `WithBot ℝ` satisfy $u + v = 0$, then $u = 0$ and $v = 0$. -/
lemma withBot_eq_zero_of_nonpos_add_eq_zero {u v : WithBot ℝ}
    (hu : u ≤ (0 : WithBot ℝ)) (hv : v ≤ (0 : WithBot ℝ)) (hsum : u + v = (0 : WithBot ℝ)) :
    u = 0 ∧ v = 0 := by
  cases u with | bot => simp at hsum | coe a =>
    cases v with | bot => simp at hsum | coe b =>
      rw [← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_eq_coe] at hsum
      rw [← WithBot.coe_zero, WithBot.coe_le_coe] at hu hv
      have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      simp [ha0, hb0]

/-- Shifting a prepended symbol recovers the tail trajectory. -/
lemma shift_oneSidedMarkovCons {T : ι → ι → Prop}
    (a : ι) (x : Dynamics.OneSidedMarkovSpace T) (h : T a (x.1 0)) :
    Dynamics.oneSidedMarkovShift T (Dynamics.oneSidedMarkovCons a x h) = x := by
  ext k; simp [Dynamics.oneSidedMarkovShift_val_apply, Dynamics.oneSidedMarkovCons_def]

/-- Any 1-step preimage $z$ of $x$ equals `oneSidedMarkovCons (z.1 0) x _`. -/
lemma oneSidedMarkovCons_self_of_shift_eq {T : ι → ι → Prop}
    {x z : Dynamics.OneSidedMarkovSpace T} (hz : Dynamics.oneSidedMarkovShift T z = x) :
    ∃ hstep : T (z.1 0) (x.1 0), Dynamics.oneSidedMarkovCons (z.1 0) x hstep = z := by
  have hstep : T (z.1 0) (x.1 0) := by
    rw [← hz, Dynamics.oneSidedMarkovShift_val_apply]; exact z.2 0
  refine ⟨hstep, ?_⟩
  ext k; cases k with
  | zero => simp [Dynamics.oneSidedMarkovCons_def]
  | succ k =>
    rw [← Dynamics.oneSidedMarkovShift_val_apply T z k, hz]; simp [Dynamics.oneSidedMarkovCons_def]

private lemma two_zpow_neg_eq_half_pow (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

/-- For every $\varepsilon > 0$, there exists $N \in \mathbb{N}$ with $2^{-N} < \varepsilon$. -/
lemma exists_two_zpow_lt {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, (2 : ℝ) ^ (-(N : ℤ)) < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨N, by rwa [two_zpow_neg_eq_half_pow]⟩

/-- $(1/2)^{n + 1} \to 0$ as $n \to \infty$. -/
lemma tendsto_half_pow_add_one :
    Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

private lemma sftDist_lt_of_agreesUpTo_succ {T : ι → ι → Prop}
    {x u : Dynamics.OneSidedMarkovSpace T} {N : ℕ} {ε : ℝ}
    (hagree : Dynamics.OneSidedAgreesUpTo (N + 1) x u) (hN : (2 : ℝ) ^ (-(N : ℤ)) < ε) :
    sftDist x u < ε :=
  ((sftDist_le_pow_iff.mpr hagree).trans
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))).trans_lt hN

/-- Cylinder sets `{w | OneSidedAgreesUpTo n y w}` are open in the product topology. -/
lemma isOpen_oneSidedAgreesUpTo [TopologicalSpace ι] [DiscreteTopology ι]
    {T : ι → ι → Prop} (n : ℕ) (y : Dynamics.OneSidedMarkovSpace T) :
    IsOpen {w : Dynamics.OneSidedMarkovSpace T | Dynamics.OneSidedAgreesUpTo n y w} := by
  have heq : {w : Dynamics.OneSidedMarkovSpace T | Dynamics.OneSidedAgreesUpTo n y w} =
      ⋂ j : Fin n, (fun w : Dynamics.OneSidedMarkovSpace T ↦ w.1 j.1) ⁻¹' {y.1 j.1} := by
    ext w; simp only [Dynamics.oneSidedAgreesUpTo_iff, mem_ofPred_eq, mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h j ↦ (h j.1 j.2).symm, fun h k hk ↦ (h ⟨k, hk⟩).symm⟩
  rw [heq]; exact isOpen_iInter_of_finite fun j ↦
    (isOpen_discrete _).preimage ((continuous_apply j.1).comp continuous_subtype_val)

/-- Convergence in the product topology implies `sftDist y (seq n) → 0`. -/
lemma tendsto_sftDist_zero_of_tendsto [TopologicalSpace ι] [DiscreteTopology ι]
    {T : ι → ι → Prop} {seq : ℕ → Dynamics.OneSidedMarkovSpace T}
    {y : Dynamics.OneSidedMarkovSpace T} (hlim : Tendsto seq atTop (𝓝 y)) :
    Tendsto (fun n ↦ sftDist y (seq n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := exists_two_zpow_lt hε
  refine (hlim.eventually ((isOpen_oneSidedAgreesUpTo (N + 1) y).mem_nhds
    (fun _ _ ↦ rfl))).mono fun n hn ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sftDist_nonneg y (seq n))]
  exact sftDist_lt_of_agreesUpTo_succ hn hN

/-- Geometric-series bound on $m$-step Birkhoff sums for trajectories agreeing up to $m + r$. -/
lemma abs_birkhoffSum_sub_le_of_agreesUpTo_add {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    {m r : ℕ} {u w : Dynamics.OneSidedMarkovSpace T}
    (hagree : Dynamics.OneSidedAgreesUpTo (m + r) u w) :
    |birkhoffSum (Dynamics.oneSidedMarkovShift T) A m u -
      birkhoffSum (Dynamics.oneSidedMarkovShift T) A m w| ≤
      Dynamics.oneSidedHolderSeminorm (1 / 2) A * (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range m,
      |A ((Dynamics.oneSidedMarkovShift T)^[j] u) -
        A ((Dynamics.oneSidedMarkovShift T)^[j] w)| ≤
        Dynamics.oneSidedHolderSeminorm (1 / 2) A * (2 : ℝ) ^ (-(r : ℤ)) *
          (1 / 2 : ℝ) ^ (m - j) := by
    intro j hj; rw [Finset.mem_range] at hj
    have hj_agree : Dynamics.OneSidedAgreesUpTo ((m - j) + r)
        ((Dynamics.oneSidedMarkovShift T)^[j] u) ((Dynamics.oneSidedMarkovShift T)^[j] w) := by
      intro k hk; rw [Dynamics.oneSidedMarkovShift_iterate_val_apply,
        Dynamics.oneSidedMarkovShift_iterate_val_apply]; exact hagree (k + j) (by omega)
    calc |A ((Dynamics.oneSidedMarkovShift T)^[j] u) -
            A ((Dynamics.oneSidedMarkovShift T)^[j] w)|
        ≤ Dynamics.oneSidedHolderSeminorm (1 / 2) A * (1 / 2 : ℝ) ^ ((m - j) + r) :=
          Dynamics.abs_sub_le_oneSidedHolderSeminorm_mul_pow hA hj_agree
      _ = Dynamics.oneSidedHolderSeminorm (1 / 2) A * (2 : ℝ) ^ (-(r : ℤ)) *
            (1 / 2 : ℝ) ^ (m - j) := by
          rw [pow_add, mul_comm ((1 / 2 : ℝ) ^ (m - j)), ← two_zpow_neg_eq_half_pow]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]; clear hagree hterm
  have hgeom : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (m - j) ≤ 1 := by
    have hsum : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (m - j) = 1 - (1 / 2 : ℝ) ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ']
        have hshift_sum : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (m + 1 - (k + 1)) =
            ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (m - k) :=
          Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
        rw [hshift_sum, ih, Nat.sub_zero]; ring
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
  exact mul_le_of_le_one_right
    (mul_nonneg (Dynamics.oneSidedHolderSeminorm_nonneg (by norm_num) A) (by positivity)) hgeom

end BasicBounds

section TechMane

variable {ι : Type*}

/-- **Lemma `lem-techmane`** (frequent form): if $\overline{\xi}_n \to x$,
$\sigma^{k_n}(\overline{\xi}_n) = y$ with $k_n \ge 1$ eventually, and
$L \le \limsup_{n \to \infty} S_{k_n}(A)(\overline{\xi}_n)$, then $L \le S(x, y)$. -/
theorem manePotential_ge_of_frequently {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : ∀ x, A x ≤ 0)
    {x y : Dynamics.OneSidedMarkovSpace T}
    {ξ : ℕ → Dynamics.OneSidedMarkovSpace T} {k : ℕ → ℕ}
    (hξ : Tendsto (fun n ↦ sftDist x (ξ n)) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, 1 ≤ k n)
    (hshift : ∀ᶠ n in atTop, (Dynamics.oneSidedMarkovShift T)^[k n] (ξ n) = y)
    {L : ℝ}
    (hL : ∀ δ : ℝ, 0 < δ →
      ∃ᶠ n in atTop, L - δ ≤ birkhoffSum (Dynamics.oneSidedMarkovShift T) A (k n) (ξ n)) :
    (L : WithBot ℝ) ≤ manePotential T A x y := by
  have hL_nonpos : L ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨n, hnL, _⟩ := ((hL δ hδ).and_eventually hk).exists
    have hsum_le : birkhoffSum (Dynamics.oneSidedMarkovShift T) A (k n) (ξ n) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hA _
    linarith
  rw [le_manePotential_iff_of_nonpos (WithBot.coe_le_coe.mpr hL_nonpos)]
  intro ε hε
  refine manePotentialEps_le_coe_of_forall_pos fun δ hδ ↦ ?_
  have hdist : ∀ᶠ n in atTop, sftDist x (ξ n) < ε := hξ.eventually (gt_mem_nhds hε)
  obtain ⟨n, hnL, hndist, hnk, hnshift⟩ :=
    ((hL δ hδ).and_eventually (hdist.and (hk.and hshift))).exists
  exact (WithBot.coe_le_coe.mpr hnL).trans
    (birkhoffSum_le_manePotentialEps hA hnk hnshift hndist)

/-- **Lemma `lem-techmane`** (eventual lower bound): if $\overline{\xi}_n \to x$,
$\sigma^{k_n}(\overline{\xi}_n) = y$ with $k_n \ge 1$ eventually, and eventually
$L \le S_{k_n}(A)(\overline{\xi}_n)$, then $L \le S(x, y)$. -/
theorem manePotential_ge_of_tendsto {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : ∀ x, A x ≤ 0)
    {x y : Dynamics.OneSidedMarkovSpace T}
    {ξ : ℕ → Dynamics.OneSidedMarkovSpace T} {k : ℕ → ℕ}
    (hξ : Tendsto (fun n ↦ sftDist x (ξ n)) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, 1 ≤ k n)
    (hshift : ∀ᶠ n in atTop, (Dynamics.oneSidedMarkovShift T)^[k n] (ξ n) = y)
    {L : ℝ}
    (hL : ∀ᶠ n in atTop, L ≤ birkhoffSum (Dynamics.oneSidedMarkovShift T) A (k n) (ξ n)) :
    (L : WithBot ℝ) ≤ manePotential T A x y :=
  manePotential_ge_of_frequently hA hξ hk hshift fun _ hδ ↦
    (hL.mono fun _ hn ↦ by linarith).frequently

end TechMane

section LemaManebon

variable {ι : Type*}

/-- Extract a trajectory witness from a strict lower bound on `manePotentialEps`. -/
lemma exists_witness_of_lt_manePotentialEps {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : ∀ x, A x ≤ 0) {ε : ℝ}
    {x y : Dynamics.OneSidedMarkovSpace T} {c : ℝ}
    (hc : (c : WithBot ℝ) < manePotentialEps T A ε x y) :
    ∃ (n : ℕ) (z : Dynamics.OneSidedMarkovSpace T),
      1 ≤ n ∧ (Dynamics.oneSidedMarkovShift T)^[n] z = y ∧ sftDist x z < ε ∧
        c < birkhoffSum (Dynamics.oneSidedMarkovShift T) A n z := by
  have : Nonempty (Dynamics.OneSidedMarkovSpace T) := ⟨y⟩
  rw [manePotentialEps_def, lt_ciSup_iff (bddAbove_manePotentialEps_range hA ε x y)] at hc
  obtain ⟨n, hn⟩ := hc
  by_cases hn1 : 1 ≤ n
  · rw [ciSup_pos hn1, lt_ciSup_iff (bddAbove_manePotentialEps_z hA ε x y n)] at hn
    obtain ⟨z, hz⟩ := hn
    by_cases hshift : (Dynamics.oneSidedMarkovShift T)^[n] z = y
    · rw [ciSup_pos hshift] at hz
      by_cases hdist : sftDist x z < ε
      · rw [ciSup_pos hdist, WithBot.coe_lt_coe] at hz; exact ⟨n, z, hn1, hshift, hdist, hz⟩
      · rw [iSup, Set.range_eq_empty_iff.mpr ⟨fun h ↦ hdist h⟩] at hz; simp at hz
    · rw [iSup, Set.range_eq_empty_iff.mpr ⟨fun h ↦ hshift h⟩] at hz; simp at hz
  · rw [iSup, Set.range_eq_empty_iff.mpr ⟨fun h ↦ hn1 h⟩] at hn; simp at hn

/-- Extract an $(\varepsilon, \eta)$-approximating trajectory when `manePotential T A x y = s`. -/
lemma exists_witness_of_eq_coe {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : ∀ x, A x ≤ 0)
    {x y : Dynamics.OneSidedMarkovSpace T} {s : ℝ} (hs : manePotential T A x y = (s : WithBot ℝ))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (n : ℕ) (z : Dynamics.OneSidedMarkovSpace T),
      1 ≤ n ∧ (Dynamics.oneSidedMarkovShift T)^[n] z = y ∧ sftDist x z < ε ∧
        s - η < birkhoffSum (Dynamics.oneSidedMarkovShift T) A n z :=
  exists_witness_of_lt_manePotentialEps hA
    (lt_of_lt_of_le (WithBot.coe_lt_coe.mpr (by linarith))
      (hs ▸ manePotential_le_manePotentialEps T A hε x y))

private lemma isOneSidedPrefix_of_shift_eq_and_agreesUpTo_one {T : ι → ι → Prop}
    {m : ℕ} {u v y : Dynamics.OneSidedMarkovSpace T}
    (hshift : (Dynamics.oneSidedMarkovShift T)^[m] u = y)
    (hagree : Dynamics.OneSidedAgreesUpTo 1 y v) :
    Dynamics.IsOneSidedPrefix T m v (fun i : Fin m ↦ u.1 i.1) := by
  refine ⟨fun k _ ↦ u.2 k, fun _ ↦ ?_⟩
  have hu_end : u.1 m = y.1 0 := by
    rw [← zero_add m, ← Dynamics.oneSidedMarkovShift_iterate_val_apply T m u 0, hshift]
  have hstep := u.2 (m - 1)
  rw [show m - 1 + 1 = m by omega, hu_end, hagree 0 zero_lt_one] at hstep; exact hstep

private lemma prefixCons_eq_of_shift_eq {T : ι → ι → Prop}
    {m : ℕ} {u y : Dynamics.OneSidedMarkovSpace T}
    (hshift : (Dynamics.oneSidedMarkovShift T)^[m] u = y)
    (hw : Dynamics.IsOneSidedPrefix T m y (fun i : Fin m ↦ u.1 i.1)) :
    Dynamics.oneSidedPrefixCons (fun i : Fin m ↦ u.1 i.1) y hw = u := by
  ext k; by_cases hkm : k < m
  · rw [Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ hkm]
  · have hge : m ≤ k := Nat.not_lt.mp hkm
    rw [Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ hge, ← hshift,
      Dynamics.oneSidedMarkovShift_iterate_val_apply, Nat.sub_add_cancel hge]

private lemma sftDist_prefixCons_le {T : ι → ι → Prop}
    {m r : ℕ} {u v y : Dynamics.OneSidedMarkovSpace T}
    (hshift : (Dynamics.oneSidedMarkovShift T)^[m] u = y)
    (hw : Dynamics.IsOneSidedPrefix T m v (fun i : Fin m ↦ u.1 i.1))
    (hagree : Dynamics.OneSidedAgreesUpTo r y v) :
    sftDist u (Dynamics.oneSidedPrefixCons (fun i : Fin m ↦ u.1 i.1) v hw) ≤
      (2 : ℝ) ^ (-((m + r : ℕ) : ℤ)) := by
  rw [sftDist_le_pow_iff]; intro k hk; by_cases hkm : k < m
  · rw [Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ hkm]
  · have hge : m ≤ k := Nat.not_lt.mp hkm
    rw [Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ hge,
      ← hagree (k - m) (Nat.sub_lt_left_of_lt_add hge hk), ← hshift,
      Dynamics.oneSidedMarkovShift_iterate_val_apply, Nat.sub_add_cancel hge]

private lemma exists_sftDist_eq_zpow {T : ι → ι → Prop}
    {x y : Dynamics.OneSidedMarkovSpace T} (hne : x ≠ y) :
    ∃ r : ℕ, sftDist x y = (2 : ℝ) ^ (-(r : ℤ)) ∧ Dynamics.OneSidedAgreesUpTo r x y := by
  classical
  have hex : ∃ k, x.1 k ≠ y.1 k := by
    by_contra h; push Not at h; exact hne (Subtype.ext (funext h))
  have hr : sftDist x y = (2 : ℝ) ^ (-(Nat.find hex : ℤ)) := by rw [sftDist_def, dite_eq_left hex]
  exact ⟨Nat.find hex, hr, sftDist_le_pow_iff.mp (le_of_eq hr)⟩

private lemma birkhoffSum_prefix_sub_le_of_dist_lt {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    {m : ℕ} {u y v : Dynamics.OneSidedMarkovSpace T}
    (hmu : (Dynamics.oneSidedMarkovShift T)^[m] u = y)
    (hw : Dynamics.IsOneSidedPrefix T m v (fun i : Fin m ↦ u.1 i.1))
    {η : ℝ} (hη : 0 < η)
    (hdist : sftDist y v ≤ η / (Dynamics.oneSidedHolderSeminorm (1 / 2) A + 1)) :
    |birkhoffSum (Dynamics.oneSidedMarkovShift T) A m u -
      birkhoffSum (Dynamics.oneSidedMarkovShift T) A m
        (Dynamics.oneSidedPrefixCons (fun i : Fin m ↦ u.1 i.1) v hw)| ≤ η := by
  by_cases hyv : y = v
  · subst hyv; rw [prefixCons_eq_of_shift_eq hmu hw, sub_self, abs_zero]; exact hη.le
  · obtain ⟨r, hr, hagree_r⟩ := exists_sftDist_eq_zpow hyv
    have hle := abs_birkhoffSum_sub_le_of_agreesUpTo_add hA
      (sftDist_le_pow_iff.mp (sftDist_prefixCons_le hmu hw hagree_r))
    rw [← hr] at hle
    exact hle.trans (mul_le_of_le_div_add_one
      (Dynamics.oneSidedHolderSeminorm_nonneg (by norm_num) A) hη hdist)

private lemma exists_concat_orbit {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    {m n : ℕ} {u y v z : Dynamics.OneSidedMarkovSpace T}
    (hmu : (Dynamics.oneSidedMarkovShift T)^[m] u = y)
    (hnv : (Dynamics.oneSidedMarkovShift T)^[n] v = z)
    (hagree1 : Dynamics.OneSidedAgreesUpTo 1 y v)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hv_eps : sftDist y v < ε)
    (hv_eta : sftDist y v ≤ η / (Dynamics.oneSidedHolderSeminorm (1 / 2) A + 1)) :
    ∃ w : Dynamics.OneSidedMarkovSpace T,
      (Dynamics.oneSidedMarkovShift T)^[m + n] w = z ∧
      sftDist u w < ε ∧
      (∀ k < m, w.1 k = u.1 k) ∧
      birkhoffSum (Dynamics.oneSidedMarkovShift T) A m u +
        birkhoffSum (Dynamics.oneSidedMarkovShift T) A n v - η ≤
        birkhoffSum (Dynamics.oneSidedMarkovShift T) A (m + n) w := by
  have hw := isOneSidedPrefix_of_shift_eq_and_agreesUpTo_one hmu hagree1
  let w := Dynamics.oneSidedPrefixCons (fun i : Fin m ↦ u.1 i.1) v hw
  refine ⟨w, ?_, ?_, fun k hk ↦ Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ hk, ?_⟩
  · rw [add_comm, Function.iterate_add_apply,
      Dynamics.oneSidedMarkovShift_iterate_oneSidedPrefixCons, hnv]
  · by_cases hyv_eq : y = v
    · subst hyv_eq; dsimp [w]; rw [prefixCons_eq_of_shift_eq hmu hw, sftDist_self]; exact hε
    · obtain ⟨r, hr, hagree_r⟩ := exists_sftDist_eq_zpow hyv_eq
      calc sftDist u w ≤ (2 : ℝ) ^ (-((m + r : ℕ) : ℤ)) := sftDist_prefixCons_le hmu hw hagree_r
        _ ≤ (2 : ℝ) ^ (-(r : ℤ)) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        _ = sftDist y v := hr.symm
        _ < ε := hv_eps
  · have hdistort := birkhoffSum_prefix_sub_le_of_dist_lt hA hmu hw hη hv_eta
    rw [birkhoffSum_nat_add, Dynamics.oneSidedMarkovShift_iterate_oneSidedPrefixCons]
    linarith [(abs_sub_le_iff.mp hdistort).1]

/-- **Lemma `lemaManebon`, item 1**: triangle inequality $S(x, y) + S(y, z) \le S(x, z)$. -/
theorem manePotential_add_le {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) (x y z : Dynamics.OneSidedMarkovSpace T) :
    manePotential T A x y + manePotential T A y z ≤ manePotential T A x z := by
  cases hxy : manePotential T A x y with | bot => simp | coe a =>
    cases hyz : manePotential T A y z with | bot => simp | coe b =>
      have ha0 : a ≤ 0 := WithBot.coe_le_coe.mp (hxy ▸ manePotential_nonpos hA_nonpos x y)
      have hb0 : b ≤ 0 := WithBot.coe_le_coe.mp (hyz ▸ manePotential_nonpos hA_nonpos y z)
      rw [← WithBot.coe_add]
      refine (le_manePotential_iff_of_nonpos (WithBot.coe_le_coe.mpr (by linarith))).mpr fun ε hε ↦
        manePotentialEps_le_coe_of_forall_pos fun δ hδ ↦ ?_
      let C := Dynamics.oneSidedHolderSeminorm (1 / 2) A
      have hC_nn : 0 ≤ C := Dynamics.oneSidedHolderSeminorm_nonneg (by norm_num) A
      obtain ⟨m, u, _, hmu, hxu_dist, hmu_sum⟩ := exists_witness_of_eq_coe hA_nonpos hxy
        (lt_min hε (by positivity : 0 < (δ / 3) / (C + 1))) (by positivity : 0 < δ / 3)
      obtain ⟨n, v, _, hnv, hyv_dist, hnv_sum⟩ := exists_witness_of_eq_coe hA_nonpos hyz
        (lt_min zero_lt_one (lt_min hε (by positivity : 0 < (δ / 3) / (C + 1))))
        (by positivity : 0 < δ / 3)
      obtain ⟨w, hw_shift, huw_dist, _, hw_sum⟩ := exists_concat_orbit hA hmu hnv
        (sftDist_lt_pow_iff.mp (by simpa using hyv_dist.trans_le (min_le_left _ _)))
        hε (by positivity : 0 < δ / 3)
        ((hyv_dist.trans_le (min_le_right _ _)).trans_le (min_le_left _ _))
        ((hyv_dist.le.trans (min_le_right _ _)).trans (min_le_right _ _))
      exact (WithBot.coe_le_coe.mpr (by linarith)).trans
        (birkhoffSum_le_manePotentialEps hA_nonpos (by omega : 1 ≤ m + n) hw_shift
          ((sftDist_ultrametric x u w).trans_lt
            (max_lt (hxu_dist.trans_le (min_le_left _ _)) huw_dist)))

/-- For any $x \in \Omega$, $\varepsilon > 0$, $R \in \mathbb{N}$, and $\eta > 0$, there exist
$M \ge R$ and $w$ with $\sigma^M(w) = x$, $d(x, w) < \varepsilon$, and $S_M(A)(w) \ge -\eta$. -/
theorem exists_return_orbit_of_mem_aubrySet {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0)
    {x : Dynamics.OneSidedMarkovSpace T} (hx : x ∈ aubrySet T A)
    {ε : ℝ} (hε : 0 < ε) (R : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (M : ℕ) (w : Dynamics.OneSidedMarkovSpace T),
      R ≤ M ∧ 1 ≤ M ∧ (Dynamics.oneSidedMarkovShift T)^[M] w = x ∧
        sftDist x w < ε ∧ -η ≤ birkhoffSum (Dynamics.oneSidedMarkovShift T) A M w := by
  induction R generalizing ε η with
  | zero =>
    obtain ⟨M, w, hM1, hshift, hdist, hsum⟩ :=
      exists_witness_of_eq_coe hA_nonpos (mem_aubrySet_iff.mp hx) hε hη
    exact ⟨M, w, Nat.zero_le M, hM1, hshift, hdist, by linarith⟩
  | succ R ih =>
    obtain ⟨M₁, w₁, hM₁R, hM₁1, hshift₁, hdist₁, hsum₁⟩ := ih hε (half_pos hη)
    let C := Dynamics.oneSidedHolderSeminorm (1 / 2) A
    have hC_nn : 0 ≤ C := Dynamics.oneSidedHolderSeminorm_nonneg (by norm_num) A
    obtain ⟨M₂, w₂, hM₂1, hshift₂, hdist₂, hsum₂⟩ :=
      exists_witness_of_eq_coe hA_nonpos (mem_aubrySet_iff.mp hx)
        (lt_min zero_lt_one (lt_min hε (by positivity : 0 < (η / 4) / (C + 1))))
        (by positivity : 0 < η / 4)
    obtain ⟨w, hw_shift, hw₁w_dist, _, hw_sum⟩ := exists_concat_orbit hA hshift₁ hshift₂
      (sftDist_lt_pow_iff.mp (by simpa using hdist₂.trans_le (min_le_left _ _)))
      hε (by positivity : 0 < η / 4)
      ((hdist₂.trans_le (min_le_right _ _)).trans_le (min_le_left _ _))
      ((hdist₂.le.trans (min_le_right _ _)).trans (min_le_right _ _))
    exact ⟨M₁ + M₂, w, by omega, by omega, hw_shift,
      (sftDist_ultrametric x w₁ w).trans_lt (max_lt hdist₁ hw₁w_dist), by linarith⟩

private lemma exists_connecting_prefix_of_pow_pos [Fintype ι] [DecidableEq ι]
    {T : ι → ι → Prop} {M₀ : ℕ}
    (hpow_pos : ∀ a b : ι, 0 < (Matrix.transitionMatrix ℝ T ^ M₀) a b)
    (a : ι) (y : Dynamics.OneSidedMarkovSpace T) :
    ∃ (v : Fin (M₀ + 1) → ι), Dynamics.IsOneSidedPrefix T (M₀ + 1) y v ∧ v 0 = a := by
  cases M₀ with
  | zero =>
    have ha : a = y.1 0 := by
      have h := hpow_pos a (y.1 0); rw [pow_zero, Matrix.one_apply] at h
      split_ifs at h <;> simp_all
    have hy10 : y.1 1 = y.1 0 := by
      have h := hpow_pos (y.1 1) (y.1 0); rw [pow_zero, Matrix.one_apply] at h
      split_ifs at h <;> simp_all
    refine ⟨fun _ ↦ a, ⟨fun k hk ↦ by omega, fun _ ↦ ?_⟩, rfl⟩
    conv_lhs => rw [ha]
    conv_rhs => rw [← hy10]
    exact y.2 0
  | succ m =>
    obtain ⟨u, hu_word, _, hur⟩ :=
      Dynamics.exists_isMarkovWord_of_pow_pos (hpow_pos (y.1 0) (y.1 0))
    have hpred : T (u ⟨m, by omega⟩) (y.1 0) := by
      have hstep := hu_word ⟨m, by omega⟩
      rw [show (⟨m, by omega⟩ : Fin (m + 1)).succ = Fin.last (m + 1) by ext; simp, hur] at hstep
      exact hstep
    obtain ⟨v, hv_word, hv0, hvr⟩ :=
      Dynamics.exists_isMarkovWord_of_pow_pos (hpow_pos a (u ⟨m, by omega⟩))
    refine ⟨v, ⟨fun k hk ↦ hv_word ⟨k, by omega⟩, fun _ ↦ ?_⟩, hv0⟩
    rw [show (⟨m + 1 + 1 - 1, by omega⟩ : Fin (m + 1 + 1)) = Fin.last (m + 1) by ext; simp, hvr]
    exact hpred

private lemma birkhoffSum_ge_neg_mul_supNorm {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (n : ℕ) (u : Dynamics.OneSidedMarkovSpace T) :
    -((n : ℝ) * Dynamics.oneSidedSupNorm A) ≤
      birkhoffSum (Dynamics.oneSidedMarkovShift T) A n u := by
  rw [birkhoffSum]
  have hle : ∑ k ∈ Finset.range n, (-Dynamics.oneSidedSupNorm A) ≤
      ∑ k ∈ Finset.range n, A ((Dynamics.oneSidedMarkovShift T)^[k] u) :=
    Finset.sum_le_sum fun k _ ↦ by
      linarith [(abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hA
        ((Dynamics.oneSidedMarkovShift T)^[k] u))).1]
  simpa [Finset.sum_const, nsmul_eq_mul] using hle

private lemma manePotential_ge_neg_const_of_mem_aubrySet [Fintype ι] [DecidableEq ι]
    {T : ι → ι → Prop} {M₀ : ℕ}
    (hpow_pos : ∀ a b : ι, 0 < (Matrix.transitionMatrix ℝ T ^ M₀) a b)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0)
    {x : Dynamics.OneSidedMarkovSpace T} (hx : x ∈ aubrySet T A)
    (y : Dynamics.OneSidedMarkovSpace T) :
    ((-((M₀ + 1 : ℝ) * Dynamics.oneSidedSupNorm A +
      Dynamics.oneSidedHolderSeminorm (1 / 2) A) : ℝ) : WithBot ℝ) ≤
      manePotential T A x y := by
  obtain ⟨v, hv_pref, hv0⟩ := exists_connecting_prefix_of_pow_pos hpow_pos (x.1 0) y
  let u := Dynamics.oneSidedPrefixCons v y hv_pref
  have hu0 : u.1 0 = x.1 0 := by
    rw [Dynamics.oneSidedPrefixCons_val_of_lt v y hv_pref (by omega)]; exact hv0
  have hu_shift : (Dynamics.oneSidedMarkovShift T)^[M₀ + 1] u = y :=
    Dynamics.oneSidedMarkovShift_iterate_oneSidedPrefixCons v y hv_pref
  let C := Dynamics.oneSidedHolderSeminorm (1 / 2) A
  have hC_nn : 0 ≤ C := Dynamics.oneSidedHolderSeminorm_nonneg (by norm_num) A
  let B := -((M₀ + 1 : ℝ) * Dynamics.oneSidedSupNorm A + C)
  have hB_nonpos : B ≤ 0 := by
    have hmul : 0 ≤ (M₀ + 1 : ℝ) * Dynamics.oneSidedSupNorm A :=
      mul_nonneg (by positivity) (Dynamics.oneSidedSupNorm_nonneg A)
    dsimp [B]; linarith
  refine (le_manePotential_iff_of_nonpos (WithBot.coe_le_coe.mpr hB_nonpos)).mpr fun ε hε ↦
    manePotentialEps_le_coe_of_forall_pos fun η hη ↦ ?_
  obtain ⟨N, hN'⟩ := exists_two_zpow_lt hε
  obtain ⟨M', w', hM'N, _, hw'_shift, hw'_dist, hw'_sum⟩ :=
    exists_return_orbit_of_mem_aubrySet hA hA_nonpos hx
      (by positivity : 0 < (2 : ℝ) ^ (-(N : ℤ))) (N + 1) (by positivity : 0 < η)
  have hwu_agree1 : Dynamics.OneSidedAgreesUpTo 1 x u :=
    fun k hk ↦ by cases k with | zero => exact hu0.symm | succ _ => omega
  have hw'_pref := isOneSidedPrefix_of_shift_eq_and_agreesUpTo_one hw'_shift hwu_agree1
  let z' := Dynamics.oneSidedPrefixCons (fun i : Fin M' ↦ w'.1 i.1) u hw'_pref
  have hz'_shift : (Dynamics.oneSidedMarkovShift T)^[M' + (M₀ + 1)] z' = y := by
    rw [add_comm, Function.iterate_add_apply,
      Dynamics.oneSidedMarkovShift_iterate_oneSidedPrefixCons, hu_shift]
  have hxw'_agree : Dynamics.OneSidedAgreesUpTo (N + 1) x w' := sftDist_lt_pow_iff.mp hw'_dist
  have hxz'_agree : Dynamics.OneSidedAgreesUpTo (N + 1) x z' := fun k hk ↦ by
    rw [Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ (by omega)]; exact hxw'_agree k hk
  have hdistort : |birkhoffSum (Dynamics.oneSidedMarkovShift T) A M' w' -
      birkhoffSum (Dynamics.oneSidedMarkovShift T) A M' z'| ≤ C := by
    have hle := abs_birkhoffSum_sub_le_of_agreesUpTo_add hA
      (sftDist_le_pow_iff.mp (sftDist_prefixCons_le hw'_shift hw'_pref hwu_agree1))
    exact hle.trans (mul_le_of_le_one_right hC_nn (by norm_num : (2 : ℝ) ^ (-(1 : ℤ)) ≤ 1))
  have hu_sum := birkhoffSum_ge_neg_mul_supNorm hA (M₀ + 1) u
  have hz'_sum : birkhoffSum (Dynamics.oneSidedMarkovShift T) A (M' + (M₀ + 1)) z' =
      birkhoffSum (Dynamics.oneSidedMarkovShift T) A M' z' +
        birkhoffSum (Dynamics.oneSidedMarkovShift T) A (M₀ + 1) u := by
    rw [birkhoffSum_nat_add, Dynamics.oneSidedMarkovShift_iterate_oneSidedPrefixCons]
  have h1 := (abs_sub_le_iff.mp hdistort).1
  have hz'_ge : B - η ≤ birkhoffSum (Dynamics.oneSidedMarkovShift T) A (M' + (M₀ + 1)) z' := by
    dsimp [B] at *; push_cast at hu_sum; linarith
  exact (WithBot.coe_le_coe.mpr hz'_ge).trans
    (birkhoffSum_le_manePotentialEps hA_nonpos (by omega) hz'_shift
      (sftDist_lt_of_agreesUpTo_succ hxz'_agree hN'))

/-- For $x \in \Omega$, $S(x, y) \neq \perp$ for all $y \in X$. -/
theorem manePotential_ne_bot_of_mem_aubrySet [Fintype ι] [DecidableEq ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0)
    {x : Dynamics.OneSidedMarkovSpace T} (hx : x ∈ aubrySet T A)
    (y : Dynamics.OneSidedMarkovSpace T) :
    manePotential T A x y ≠ ⊥ := by
  obtain ⟨_, _, hpow_pos⟩ := hprim.exists_pos_pow
  have hle := manePotential_ge_neg_const_of_mem_aubrySet hpow_pos hA hA_nonpos hx y
  intro hbot; rw [hbot] at hle; exact absurd hle (by simp)

/-- Uniform lower bound on $S(x, y)$ for $x \in \Omega$ and $y \in X$. -/
lemma exists_lower_bound_manePotential_of_mem_aubrySet [Fintype ι] [DecidableEq ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ aubrySet T A, ∀ y : Dynamics.OneSidedMarkovSpace T,
      -B ≤ (manePotential T A x y).unbotD 0 := by
  obtain ⟨M₀, _, hpow_pos⟩ := hprim.exists_pos_pow
  let B := (M₀ + 1 : ℝ) * Dynamics.oneSidedSupNorm A + Dynamics.oneSidedHolderSeminorm (1 / 2) A
  refine ⟨B, add_nonneg (mul_nonneg (by positivity) (Dynamics.oneSidedSupNorm_nonneg A))
    (Dynamics.oneSidedHolderSeminorm_nonneg (by norm_num) A), fun x hx y ↦ ?_⟩
  have hle := manePotential_ge_neg_const_of_mem_aubrySet hpow_pos hA hA_nonpos hx y
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp
    (manePotential_ne_bot_of_mem_aubrySet hprim hA hA_nonpos hx y)
  rw [← hr] at hle ⊢; simpa [B] using WithBot.coe_le_coe.mp hle

/-- **Lemma `lemaManebon`, item 2** (for $x \in \Omega$): the map
$y \mapsto S(x, y)$ is Lipschitz continuous with respect to `sftDist`, with a uniform Lipschitz
constant valid across all $x \in \Omega$. -/
theorem lipschitz_manePotential_of_mem_aubrySet [Fintype ι] [DecidableEq ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ aubrySet T A, ∀ y₁ y₂ : Dynamics.OneSidedMarkovSpace T,
      |(manePotential T A x y₁).unbotD 0 - (manePotential T A x y₂).unbotD 0| ≤
        L * sftDist y₁ y₂ := by
  obtain ⟨B, _, hB_low⟩ := exists_lower_bound_manePotential_of_mem_aubrySet hprim hA hA_nonpos
  let C := Dynamics.oneSidedHolderSeminorm (1 / 2) A
  have hC_nn : 0 ≤ C := Dynamics.oneSidedHolderSeminorm_nonneg (by norm_num) A
  let L := max C B
  have hone_side : ∀ x ∈ aubrySet T A, ∀ y₁ y₂ : Dynamics.OneSidedMarkovSpace T,
      (manePotential T A x y₁).unbotD 0 - (manePotential T A x y₂).unbotD 0 ≤
        L * sftDist y₁ y₂ := by
    intro x hx y₁ y₂
    by_cases hy_eq : y₁ = y₂
    · subst hy_eq; simp
    obtain ⟨r, hr, hagree_r⟩ := exists_sftDist_eq_zpow hy_eq
    obtain ⟨s₁, hs₁⟩ := WithBot.ne_bot_iff_exists.mp
      (manePotential_ne_bot_of_mem_aubrySet hprim hA hA_nonpos hx y₁)
    obtain ⟨s₂, hs₂⟩ := WithBot.ne_bot_iff_exists.mp
      (manePotential_ne_bot_of_mem_aubrySet hprim hA hA_nonpos hx y₂)
    have hs₁_unbot : (manePotential T A x y₁).unbotD 0 = s₁ := by rw [← hs₁]; rfl
    have hs₂_unbot : (manePotential T A x y₂).unbotD 0 = s₂ := by rw [← hs₂]; rfl
    rw [hs₁_unbot, hs₂_unbot]
    have hs₁_le0 : s₁ ≤ 0 := WithBot.coe_le_coe.mp (hs₁ ▸ manePotential_nonpos hA_nonpos x y₁)
    cases r with
    | zero =>
      have hs₂_ge : -B ≤ s₂ := by simpa [hs₂_unbot] using hB_low x hx y₂
      rw [show sftDist y₁ y₂ = 1 by simpa using hr, mul_one]; linarith [le_max_right C B]
    | succ r' =>
      suffices h : s₁ - C * sftDist y₁ y₂ ≤ s₂ by
        linarith [mul_le_mul_of_nonneg_right (le_max_left C B) (sftDist_nonneg y₁ y₂)]
      have hnonpos_lhs : s₁ - C * sftDist y₁ y₂ ≤ 0 := by
        linarith [mul_nonneg hC_nn (sftDist_nonneg y₁ y₂)]
      have hcoe : ((s₁ - C * sftDist y₁ y₂ : ℝ) : WithBot ℝ) ≤ manePotential T A x y₂ := by
        refine (le_manePotential_iff_of_nonpos (WithBot.coe_le_coe.mpr hnonpos_lhs)).mpr fun ε hε ↦
          manePotentialEps_le_coe_of_forall_pos fun η hη ↦ ?_
        obtain ⟨N, hN'⟩ := exists_two_zpow_lt hε
        let ε' := min 1 (min ε ((η / 4) / (C + 1)))
        have hε' : 0 < ε' := lt_min zero_lt_one (lt_min hε (by positivity))
        obtain ⟨M, w, hMN, _, hw_shift, hw_dist, hw_sum⟩ :=
          exists_return_orbit_of_mem_aubrySet hA hA_nonpos hx hε' N (by positivity : 0 < η / 4)
        obtain ⟨n, z, _, hz_shift, hz_dist, hz_sum⟩ :=
          exists_witness_of_eq_coe hA_nonpos hs₁.symm hε' (by positivity : 0 < η / 4)
        obtain ⟨wz, hwz_shift, hwwz_dist, hwz_pref_eq, hwz_sum⟩ := exists_concat_orbit hA hw_shift
          hz_shift (sftDist_lt_pow_iff.mp (by simpa using hz_dist.trans_le (min_le_left _ _)))
          hε (by positivity : 0 < η / 4)
          ((hz_dist.trans_le (min_le_right _ _)).trans_le (min_le_left _ _))
          ((hz_dist.le.trans (min_le_right _ _)).trans (min_le_right _ _))
        have hwz_pref := isOneSidedPrefix_of_shift_eq_and_agreesUpTo_one hwz_shift
          (fun k hk ↦ hagree_r k (by omega))
        let w' := Dynamics.oneSidedPrefixCons (fun i : Fin (M + n) ↦ wz.1 i.1) y₂ hwz_pref
        have hww'_dist : sftDist w w' < ε := by
          have hle_pow : sftDist w w' ≤ (2 : ℝ) ^ (-((M : ℕ) : ℤ)) := by
            rw [sftDist_le_pow_iff]; intro k hk
            rw [Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ (by omega)]
            exact (hwz_pref_eq k hk).symm
          exact (hle_pow.trans
            (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))).trans_lt hN'
        have hdist2 : |birkhoffSum (Dynamics.oneSidedMarkovShift T) A (M + n) wz -
            birkhoffSum (Dynamics.oneSidedMarkovShift T) A (M + n) w'| ≤ C * sftDist y₁ y₂ := by
          have hle := abs_birkhoffSum_sub_le_of_agreesUpTo_add hA
            (sftDist_le_pow_iff.mp (sftDist_prefixCons_le hwz_shift hwz_pref hagree_r))
          rwa [← hr] at hle
        have hw'_sum : s₁ - C * sftDist y₁ y₂ - η ≤
            birkhoffSum (Dynamics.oneSidedMarkovShift T) A (M + n) w' := by
          linarith [(abs_sub_le_iff.mp hdist2).1]
        exact (WithBot.coe_le_coe.mpr hw'_sum).trans
          (birkhoffSum_le_manePotentialEps hA_nonpos (by omega)
            (Dynamics.oneSidedMarkovShift_iterate_oneSidedPrefixCons _ _ _)
            ((sftDist_ultrametric x w w').trans_lt
              (max_lt ((hw_dist.trans_le (min_le_right _ _)).trans_le (min_le_left _ _))
                hww'_dist)))
      rw [← hs₂] at hcoe; exact WithBot.coe_le_coe.mp hcoe
  refine ⟨L, le_max_of_le_left hC_nn, fun x hx y₁ y₂ ↦ ?_⟩
  rw [abs_le]; refine ⟨?_, hone_side x hx y₁ y₂⟩
  have hsym := hone_side x hx y₂ y₁; rw [sftDist_symm] at hsym; linarith

/-- **Lemma `lemaManebon`, item 3**: if $x \sim y$, then $S(x, z) = S(y, z)$ for all $z$. -/
theorem manePotential_eq_of_aubryRel {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) {x y : Dynamics.OneSidedMarkovSpace T}
    (hxy : aubryRel T A x y) (z : Dynamics.OneSidedMarkovSpace T) :
    manePotential T A x z = manePotential T A y z := by
  obtain ⟨hxy0, hyx0⟩ := withBot_eq_zero_of_nonpos_add_eq_zero
    (manePotential_nonpos hA_nonpos x y) (manePotential_nonpos hA_nonpos y x) (aubryRel_iff.mp hxy)
  refine le_antisymm ?_ ?_
  · have htri := manePotential_add_le hA hA_nonpos y x z; rwa [hyx0, zero_add] at htri
  · have htri := manePotential_add_le hA hA_nonpos x y z; rwa [hxy0, zero_add] at htri

/-- Symmetric version of **Lemma `lemaManebon`, item 3**:
if $x \sim y$, then $S(z, x) = S(z, y)$. -/
theorem manePotential_eq_right_of_aubryRel {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) {x y : Dynamics.OneSidedMarkovSpace T}
    (hxy : aubryRel T A x y) (z : Dynamics.OneSidedMarkovSpace T) :
    manePotential T A z x = manePotential T A z y := by
  obtain ⟨hxy0, hyx0⟩ := withBot_eq_zero_of_nonpos_add_eq_zero
    (manePotential_nonpos hA_nonpos x y) (manePotential_nonpos hA_nonpos y x) (aubryRel_iff.mp hxy)
  refine le_antisymm ?_ ?_
  · have htri := manePotential_add_le hA hA_nonpos z x y; rwa [hxy0, add_zero] at htri
  · have htri := manePotential_add_le hA hA_nonpos z y x; rwa [hyx0, add_zero] at htri

/-- Local Hölder bound $A(z) \le A(x) + \eta$ when $d(x, z) < \eta / (C + 1)$. -/
lemma apply_le_add_of_sftDist_lt {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    {x z : Dynamics.OneSidedMarkovSpace T} {η : ℝ} (hη : 0 < η)
    (hdist : sftDist x z < η / (Dynamics.oneSidedHolderSeminorm (1 / 2) A + 1)) :
    A z ≤ A x + η := by
  by_cases hxz : x = z
  · subst hxz; linarith
  · obtain ⟨r, hr, hagree_r⟩ := exists_sftDist_eq_zpow hxz
    have hvar := Dynamics.abs_sub_le_oneSidedHolderSeminorm_mul_pow hA hagree_r
    rw [← two_zpow_neg_eq_half_pow, ← hr] at hvar
    have hC_bound := mul_le_of_le_div_add_one
      (Dynamics.oneSidedHolderSeminorm_nonneg (by norm_num) A) hη hdist.le
    linarith [(abs_sub_le_iff.mp hvar).2]

/-- **Lemma `lemaManebon`, item 4**: if $\sigma(x) = y$, then $S(x, y) = A(x)$. -/
theorem manePotential_eq_of_shift {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) {x y : Dynamics.OneSidedMarkovSpace T}
    (hshift : Dynamics.oneSidedMarkovShift T x = y) :
    manePotential T A x y = (A x : WithBot ℝ) := by
  refine le_antisymm ?_ ?_
  · have hstep : ∀ η : ℝ, 0 < η → manePotential T A x y ≤ ((A x + η : ℝ) : WithBot ℝ) := by
      intro η hη
      have hε : 0 < η / (Dynamics.oneSidedHolderSeminorm (1 / 2) A + 1) := div_pos hη
        (add_pos_of_nonneg_of_pos (Dynamics.oneSidedHolderSeminorm_nonneg (by norm_num) A)
          zero_lt_one)
      refine (manePotential_le_manePotentialEps T A hε x y).trans ?_
      rw [manePotentialEps_def]
      refine ciSup_le' fun n ↦ ciSup_le' fun hn ↦ ciSup_le' fun z ↦
        ciSup_le' fun _ ↦ ciSup_le' fun hdist ↦ WithBot.coe_le_coe.mpr
          ((birkhoffSum_le_apply_of_nonpos hA_nonpos hn z).trans
            (apply_le_add_of_sftDist_lt hA hη hdist))
    cases hval : manePotential T A x y with
    | bot => simp
    | coe r =>
      refine WithBot.coe_le_coe.mpr (le_of_forall_pos_le_add fun η hη ↦ ?_)
      have h2 := hstep η hη; rw [hval, WithBot.coe_le_coe] at h2; linarith
  · refine (le_manePotential_iff_of_nonpos (WithBot.coe_le_coe.mpr (hA_nonpos x))).mpr fun ε hε ↦ ?_
    have hle := birkhoffSum_le_manePotentialEps hA_nonpos le_rfl (by simpa using hshift)
      (by rwa [sftDist_self])
    rwa [birkhoffSum_one] at hle

end LemaManebon

end Papers.arxiv_2501_10932
