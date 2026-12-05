module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Nazerian, Sahand Tangerami,
   Malbor Asllani, David Phillips, Hernan Makse, Francesco Sorrentino, "Extreme vulnerability to
   intruder attacks destabilizes network dynamics", arXiv:2502.08552 (v5),
   https://arxiv.org/abs/2502.08552. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08552.AttackModels
public import Papers.arxiv_2502_08552.Perturbation

/-!
# Small-Budget and Large-Budget Attack Asymptotics

First-order asymptotic expansions for `algConn` under single-node bidirectional and unidirectional
intruder attacks (`arXiv:2502.08552v5`), proved under standard Lean axioms:

- **Small-budget balanced digraphs**: $O(c^2)$ bounds, exact right-derivatives $-1/N$ and
  $-(N+1)/N$, and exact $N = 1$ closed forms.
- **Large-budget bidirectional attacks**: global upper bound $-2c + L_{ii}/2$, exact intercept
  limit $L_{ii}/2$, and eventual lowest-indegree optimality.
- **Large-budget unidirectional attacks**: exact finite-$N$ slope `uniSlope N` and intercept
  `uniIntercept L i`, balanced lowest-degree optimality, and $N \to \infty$ limits.
- **Counterexamples**: exact $K_2$ small-budget slopes, non-transversality of the reported
  unidirectional mode, finite-$N$ slope/coefficient gaps, and a strongly connected non-balanced
  three-node digraph where targeting a higher-indegree node is strictly more destabilizing.
-/

public section

namespace Papers.arxiv_2502_08552

open Matrix Filter Topology
open scoped BigOperators

private lemma eventually_lt_of_tendsto_add_linear {f g : ℝ → ℝ} {a b m : ℝ}
    (hf : Tendsto (fun c ↦ f c + m * c) atTop (𝓝 a))
    (hg : Tendsto (fun c ↦ g c + m * c) atTop (𝓝 b)) (hab : a < b) :
    ∀ᶠ c : ℝ in atTop, f c < g c := by
  have hdiff : Tendsto (fun c ↦ g c - f c) atTop (𝓝 (b - a)) :=
    (hg.sub hf).congr fun c ↦ by ring
  exact (hdiff.eventually (lt_mem_nhds (sub_pos.mpr hab))).mono fun c hc ↦ by linarith

section SmallCBalanced

variable {ι : Type*} [Fintype ι]

private lemma inv_sqrt_card_sq [Nonempty ι] :
    (Real.sqrt ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)))⁻¹ ^ 2 =
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))⁻¹ := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [inv_pow, Real.sq_sqrt (by positivity)]

/-- Unit transverse mode $\frac{1}{\sqrt{N(N+1)}} [1, \dots, 1, -N]^\top$ for small-budget
perturbations of a balanced Laplacian. -/
noncomputable def smallCMode : ι ⊕ Unit → ℝ :=
  (Real.sqrt ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)))⁻¹ •
    Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ -(Fintype.card ι : ℝ))
lemma smallCMode_def : smallCMode (ι := ι) =
    (Real.sqrt ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)))⁻¹ •
      Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ -(Fintype.card ι : ℝ)) := by rfl
@[simp] lemma smallCMode_inl (i : ι) : smallCMode (ι := ι) (Sum.inl i) =
    (Real.sqrt ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)))⁻¹ := by simp [smallCMode_def]
@[simp] lemma smallCMode_inr (u : Unit) : smallCMode (ι := ι) (Sum.inr u) =
    (Real.sqrt ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)))⁻¹ *
      -(Fintype.card ι : ℝ) := by simp [smallCMode_def]

lemma sum_smallCMode : ∑ k : ι ⊕ Unit, smallCMode k = 0 := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, smallCMode_inl,
    smallCMode_inr]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma dotProduct_smallCMode [Nonempty ι] : smallCMode (ι := ι) ⬝ᵥ smallCMode = 1 := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hNN1 : 0 < N * (N + 1) := by positivity
  simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    smallCMode_inl, smallCMode_inr]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show N * ((Real.sqrt (N * (N + 1)))⁻¹ * (Real.sqrt (N * (N + 1)))⁻¹) +
        (Real.sqrt (N * (N + 1)))⁻¹ * -N * ((Real.sqrt (N * (N + 1)))⁻¹ * -N) =
        (Real.sqrt (N * (N + 1)))⁻¹ ^ 2 * (N * (N + 1)) by ring,
    inv_sqrt_card_sq, inv_mul_cancel₀ hNN1.ne']

lemma dotProduct_smallCMode_padLaplacian {L : Matrix ι ι ℝ} (hL : IsZeroRowSum L) :
    smallCMode ⬝ᵥ (padLaplacian L *ᵥ smallCMode) = 0 := by
  rw [dotProduct_padLaplacian_mulVec]; simp only [smallCMode_inl]
  rw [hL.mulVec_const, dotProduct_zero]

lemma orth_smallCMode_iff [Nonempty ι] {w : ι ⊕ Unit → ℝ} (hw : ∑ k : ι ⊕ Unit, w k = 0) :
    smallCMode ⬝ᵥ w = 0 ↔ w (Sum.inr ()) = 0 ∧ ∑ i : ι, w (Sum.inl i) = 0 := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ i : ι, w (Sum.inl i) + w (Sum.inr ()) = 0 := by
    simpa [Fintype.sum_sum_type] using hw
  have hdot : smallCMode ⬝ᵥ w = -(Real.sqrt (N * (N + 1)))⁻¹ * (N + 1) * w (Sum.inr ()) := by
    simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      smallCMode_inl, smallCMode_inr, ← Finset.mul_sum]
    rw [show ∑ i : ι, w (Sum.inl i) = -w (Sum.inr ()) by linarith]; ring
  have hcoeff : -(Real.sqrt (N * (N + 1)))⁻¹ * (N + 1) ≠ 0 :=
    neg_ne_zero.mpr (by positivity) |> (mul_ne_zero · (by positivity))
  rw [hdot]
  exact ⟨fun h0 ↦ let hwr := (mul_eq_zero.mp h0).resolve_left hcoeff; ⟨hwr, by linarith⟩,
    fun ⟨hwr, _⟩ ↦ by simp [hwr]⟩

lemma smallCMode_orth_symPart_padLaplacian {L : Matrix ι ι ℝ} (hL : IsBalanced L)
    (w : ι ⊕ Unit → ℝ) : smallCMode ⬝ᵥ (symPart (padLaplacian L) *ᵥ w) = 0 := by
  have hmul : symPart (padLaplacian L) *ᵥ smallCMode = 0 := by
    ext k; cases k with
    | inl i =>
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, symPart_apply, smallCMode_inl] using
        congr_fun (hL.symPart_mulVec_const
          (Real.sqrt ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)))⁻¹) i
    | inr u => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, symPart_apply]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_symPart _).eq, hmul,
    zero_dotProduct]

lemma padLaplacian_gap [Nonempty ι] (L : Matrix ι ι ℝ) {w : ι ⊕ Unit → ℝ}
    (hw0 : ∑ k : ι ⊕ Unit, w k = 0) (hw : smallCMode ⬝ᵥ w = 0) :
    algConn L * (w ⬝ᵥ w) ≤ w ⬝ᵥ (padLaplacian L *ᵥ w) := by
  obtain ⟨hwr, hsum_inl⟩ := (orth_smallCMode_iff hw0).mp hw
  have hww : w ⬝ᵥ w = (fun i ↦ w (Sum.inl i)) ⬝ᵥ (fun i ↦ w (Sum.inl i)) := by
    simp [dotProduct, Fintype.sum_sum_type, hwr]
  rw [hww, dotProduct_padLaplacian_mulVec]; exact algConn_mul_dotProduct_le L hsum_inl

lemma dotProduct_smallCMode_attackMatUni [DecidableEq ι] (i : ι) :
    smallCMode ⬝ᵥ (attackMatUni i *ᵥ smallCMode) = -((Fintype.card ι : ℝ)⁻¹) := by
  have : Nonempty ι := ⟨i⟩; set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  rw [dotProduct_attackMatUni_mulVec, smallCMode_inl, smallCMode_inr,
    show -((Real.sqrt (N * (N + 1)))⁻¹ ^ 2) +
        (Real.sqrt (N * (N + 1)))⁻¹ * ((Real.sqrt (N * (N + 1)))⁻¹ * -N) =
        -((Real.sqrt (N * (N + 1)))⁻¹ ^ 2) * (N + 1) by ring, inv_sqrt_card_sq]
  change -((N * (N + 1))⁻¹) * (N + 1) = -(N⁻¹); field_simp

lemma dotProduct_smallCMode_attackMatBi [DecidableEq ι] (i : ι) :
    smallCMode ⬝ᵥ (attackMatBi i *ᵥ smallCMode) =
      -(((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ)) := by
  have : Nonempty ι := ⟨i⟩; set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  rw [dotProduct_attackMatBi_mulVec, smallCMode_inl, smallCMode_inr,
    show -((Real.sqrt (N * (N + 1)))⁻¹ - (Real.sqrt (N * (N + 1)))⁻¹ * -N) ^ 2 =
        -((Real.sqrt (N * (N + 1)))⁻¹ ^ 2) * (N + 1) ^ 2 by ring, inv_sqrt_card_sq]
  change -((N * (N + 1))⁻¹) * (N + 1) ^ 2 = -((N + 1) / N); field_simp

private lemma small_c_pert_bounds [Nonempty ι] {L : Matrix ι ι ℝ} (hL : IsBalanced L)
    (hpos : 0 < algConn L) (A₁ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ c : ℝ, 0 ≤ c → c ≤ δ →
      c * (smallCMode ⬝ᵥ (A₁ *ᵥ smallCMode)) - C * c ^ 2 ≤ algConn (padLaplacian L + c • A₁) ∧
      algConn (padLaplacian L + c • A₁) ≤ c * (smallCMode ⬝ᵥ (A₁ *ᵥ smallCMode)) := by
  have : Nontrivial (ι ⊕ Unit) := ⟨⟨Sum.inl (Classical.arbitrary ι), Sum.inr (), Sum.inl_ne_inr⟩⟩
  simpa only [zero_add] using
    algConn_perturbation_bounds (padLaplacian L) A₁ dotProduct_smallCMode sum_smallCMode
      (dotProduct_smallCMode_padLaplacian ((isBalanced_def L).mp hL).1)
      (fun w _ _ ↦ smallCMode_orth_symPart_padLaplacian hL w) hpos
      (fun w hw0 hw ↦ by simpa only [zero_add] using padLaplacian_gap L hw0 hw)

private lemma small_c_pert_tendsto [Nonempty ι] {L : Matrix ι ι ℝ} (hL : IsBalanced L)
    (hpos : 0 < algConn L) (A₁ : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) :
    Tendsto (fun c : ℝ ↦ algConn (padLaplacian L + c • A₁) / c) (𝓝[>] 0)
      (𝓝 (smallCMode ⬝ᵥ (A₁ *ᵥ smallCMode))) := by
  have : Nontrivial (ι ⊕ Unit) := ⟨⟨Sum.inl (Classical.arbitrary ι), Sum.inr (), Sum.inl_ne_inr⟩⟩
  simpa only [sub_zero] using
    tendsto_algConn_add_smul_sub_div_nhdsGT (padLaplacian L) A₁ dotProduct_smallCMode sum_smallCMode
      (dotProduct_smallCMode_padLaplacian ((isBalanced_def L).mp hL).1)
      (fun w _ _ ↦ smallCMode_orth_symPart_padLaplacian hL w) hpos
      (fun w hw0 hw ↦ by simpa only [zero_add] using padLaplacian_gap L hw0 hw)

/-- Quantitative small-budget expansion for a unidirectional attack on a balanced digraph. -/
theorem small_c_uni_bounds [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : IsBalanced L)
    (hpos : 0 < algConn L) (i : ι) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ c : ℝ, 0 ≤ c → c ≤ δ →
      -((Fintype.card ι : ℝ)⁻¹) * c - C * c ^ 2 ≤ algConn (augUni L (singleAttackVec i c)) ∧
      algConn (augUni L (singleAttackVec i c)) ≤ -((Fintype.card ι : ℝ)⁻¹) * c := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨δ, hδ, C, hC, hb⟩ := small_c_pert_bounds hL hpos (attackMatUni i)
  exact ⟨δ, hδ, C, hC, fun c hc0 hcδ ↦ by
    simpa [← augUni_single, dotProduct_smallCMode_attackMatUni, mul_comm] using hb c hc0 hcδ⟩

/-- Exact small-budget right-derivative $-1 / N$ for a unidirectional attack. -/
theorem small_c_uni_tendsto [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : IsBalanced L)
    (hpos : 0 < algConn L) (i : ι) :
    Tendsto (fun c : ℝ ↦ algConn (augUni L (singleAttackVec i c)) / c) (𝓝[>] 0)
      (𝓝 (-((Fintype.card ι : ℝ)⁻¹))) := by
  have : Nonempty ι := ⟨i⟩
  simpa [← augUni_single, dotProduct_smallCMode_attackMatUni] using
    small_c_pert_tendsto hL hpos (attackMatUni i)

/-- Quantitative small-budget expansion for a bidirectional attack on a balanced digraph. -/
theorem small_c_bi_bounds [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : IsBalanced L)
    (hpos : 0 < algConn L) (i : ι) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ c : ℝ, 0 ≤ c → c ≤ δ →
      -(((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ)) * c - C * c ^ 2 ≤
        algConn (augBi L (singleAttackVec i c)) ∧
      algConn (augBi L (singleAttackVec i c)) ≤
        -(((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ)) * c := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨δ, hδ, C, hC, hb⟩ := small_c_pert_bounds hL hpos (attackMatBi i)
  exact ⟨δ, hδ, C, hC, fun c hc0 hcδ ↦ by
    simpa [← augBi_single, dotProduct_smallCMode_attackMatBi, mul_comm] using hb c hc0 hcδ⟩

/-- Exact small-budget right-derivative $-(N + 1) / N$ for a bidirectional attack. -/
theorem small_c_bi_tendsto [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : IsBalanced L)
    (hpos : 0 < algConn L) (i : ι) :
    Tendsto (fun c : ℝ ↦ algConn (augBi L (singleAttackVec i c)) / c) (𝓝[>] 0)
      (𝓝 (-(((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ)))) := by
  have : Nonempty ι := ⟨i⟩
  simpa [← augBi_single, dotProduct_smallCMode_attackMatBi] using
    small_c_pert_tendsto hL hpos (attackMatBi i)

private lemma unique_unit_zeroSum_props [Unique ι] {L : Matrix ι ι ℝ} (hL : IsZeroRowSum L)
    (i : ι) {x : ι ⊕ Unit → ℝ} (hx1 : x ⬝ᵥ x = 1) (hx0 : ∑ k : ι ⊕ Unit, x k = 0) :
    x (Sum.inr ()) = -x (Sum.inl i) ∧ x (Sum.inl i) ^ 2 = 1 / 2 ∧
      x ⬝ᵥ (padLaplacian L *ᵥ x) = 0 := by
  have hL0 : L i i = 0 := by
    have hi := (isZeroRowSum_def L).mp hL i
    rwa [Finset.univ_unique, Finset.sum_singleton, Subsingleton.elim (default : ι) i] at hi
  have hxr : x (Sum.inr ()) = -x (Sum.inl i) := by
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      Subsingleton.elim (default : ι) i] at hx0; linarith
  have hxsq : x (Sum.inl i) ^ 2 = 1 / 2 := by
    simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      Subsingleton.elim (default : ι) i, hxr] at hx1; linarith
  refine ⟨hxr, hxsq, ?_⟩
  rw [dotProduct_padLaplacian_mulVec]
  simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Finset.sum_singleton,
    Subsingleton.elim (default : ι) i, hL0]; ring

/-- Exact closed form for a one-node network under a unidirectional attack: `-c`. -/
theorem algConn_augUni_unique [Unique ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : IsZeroRowSum L) (i : ι) (c : ℝ) : algConn (augUni L (singleAttackVec i c)) = -c := by
  have : Nontrivial (ι ⊕ Unit) := ⟨⟨Sum.inl i, Sum.inr (), Sum.inl_ne_inr⟩⟩
  obtain ⟨x, hx1, hx0, hval⟩ := exists_unit_zeroSum_eq_algConn (augUni L (singleAttackVec i c))
  obtain ⟨hxr, hxsq, hpad⟩ := unique_unit_zeroSum_props hL i hx1 hx0
  rw [← hval, augUni_single, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hpad, dotProduct_attackMatUni_mulVec, hxr,
    show 0 + c * (-(x (Sum.inl i) ^ 2) + x (Sum.inl i) * -x (Sum.inl i)) =
      -2 * c * x (Sum.inl i) ^ 2 by ring, hxsq]; ring

/-- Exact closed form for a one-node network under a bidirectional attack: `-2 * c`. -/
theorem algConn_augBi_unique [Unique ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : IsZeroRowSum L) (i : ι) (c : ℝ) :
    algConn (augBi L (singleAttackVec i c)) = -2 * c := by
  have : Nontrivial (ι ⊕ Unit) := ⟨⟨Sum.inl i, Sum.inr (), Sum.inl_ne_inr⟩⟩
  obtain ⟨x, hx1, hx0, hval⟩ := exists_unit_zeroSum_eq_algConn (augBi L (singleAttackVec i c))
  obtain ⟨hxr, hxsq, hpad⟩ := unique_unit_zeroSum_props hL i hx1 hx0
  rw [← hval, augBi_single, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hpad, dotProduct_attackMatBi_mulVec, hxr,
    show 0 + c * -(x (Sum.inl i) - -x (Sum.inl i)) ^ 2 = -4 * c * x (Sum.inl i) ^ 2 by ring,
    hxsq]; ring

end SmallCBalanced

section LargeCBidirectional

variable {ι : Type*} [DecidableEq ι]

private lemma inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Unit transverse eigenvector of `attackMatBi i` with eigenvalue $-2$. -/
noncomputable def largeCBiMode (i : ι) : ι ⊕ Unit → ℝ :=
  (Real.sqrt 2)⁻¹ • Sum.elim (fun j ↦ if j = i then (-1 : ℝ) else 0) (fun _ ↦ (1 : ℝ))
lemma largeCBiMode_def (i : ι) : largeCBiMode i =
    (Real.sqrt 2)⁻¹ • Sum.elim (fun j ↦ if j = i then (-1 : ℝ) else 0) (fun _ ↦ (1 : ℝ)) := by rfl
@[simp] lemma largeCBiMode_inl (i j : ι) :
    largeCBiMode i (Sum.inl j) = if j = i then -(Real.sqrt 2)⁻¹ else 0 := by
  simp only [largeCBiMode_def, Pi.smul_apply, Sum.elim_inl, smul_eq_mul]; split_ifs <;> ring
@[simp] lemma largeCBiMode_inr (i : ι) (u : Unit) : largeCBiMode i (Sum.inr u) = (Real.sqrt 2)⁻¹ :=
  by simp [largeCBiMode_def]

variable [Fintype ι]

lemma sum_largeCBiMode (i : ι) : ∑ k : ι ⊕ Unit, largeCBiMode i k = 0 := by
  simp [Fintype.sum_sum_type]

lemma dotProduct_largeCBiMode (i : ι) : largeCBiMode i ⬝ᵥ largeCBiMode i = 1 := by
  simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    largeCBiMode_inl, largeCBiMode_inr, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [show -(Real.sqrt 2)⁻¹ * -(Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ =
      2 * (Real.sqrt 2)⁻¹ ^ 2 by ring, inv_sqrt_two_sq]; norm_num

lemma dotProduct_largeCBiMode_attackMatBi (i : ι) :
    largeCBiMode i ⬝ᵥ (attackMatBi i *ᵥ largeCBiMode i) = -2 := by
  rw [dotProduct_attackMatBi_mulVec, largeCBiMode_inl, largeCBiMode_inr]; simp only [↓reduceIte]
  rw [show -(-(Real.sqrt 2)⁻¹ - (Real.sqrt 2)⁻¹) ^ 2 = -4 * (Real.sqrt 2)⁻¹ ^ 2 by ring,
    inv_sqrt_two_sq]; norm_num

lemma orth_largeCBiMode_iff (i : ι) (w : ι ⊕ Unit → ℝ) :
    largeCBiMode i ⬝ᵥ w = 0 ↔ w (Sum.inl i) = w (Sum.inr ()) := by
  have hdot : largeCBiMode i ⬝ᵥ w = (Real.sqrt 2)⁻¹ * (w (Sum.inr ()) - w (Sum.inl i)) := by
    simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      largeCBiMode_inl, largeCBiMode_inr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]; ring
  have hne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hdot, mul_eq_zero]
  exact ⟨fun h ↦ by linarith [h.resolve_left hne], fun h ↦ Or.inr (by linarith)⟩

lemma largeCBiMode_orth_symPart_attackMatBi (i : ι) {w : ι ⊕ Unit → ℝ}
    (hw : largeCBiMode i ⬝ᵥ w = 0) : largeCBiMode i ⬝ᵥ (symPart (attackMatBi i) *ᵥ w) = 0 := by
  have heig : symPart (attackMatBi i) *ᵥ largeCBiMode i = (-2 : ℝ) • largeCBiMode i := by
    rw [symPart_eq_self_of_isSymm (isSymm_attackMatBi i)]; ext k; cases k with
    | inl j =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, attackMatBi_inl_inl, attackMatBi_inl_inr, largeCBiMode_inl,
        largeCBiMode_inr, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]; split_ifs <;> ring
    | inr u =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, attackMatBi_inr_inl, attackMatBi_inr_inr, largeCBiMode_inl,
        largeCBiMode_inr, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_symPart _).eq, heig,
    smul_dotProduct, smul_eq_mul, hw, mul_zero]

lemma attackMatBi_gap_on_orth (i : ι) {w : ι ⊕ Unit → ℝ} (hw : largeCBiMode i ⬝ᵥ w = 0) :
    (-2 + 2 : ℝ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (attackMatBi i *ᵥ w) := by
  rw [dotProduct_attackMatBi_mulVec, (orth_largeCBiMode_iff i w).mp hw]; simp

lemma dotProduct_largeCBiMode_padLaplacian (L : Matrix ι ι ℝ) (i : ι) :
    largeCBiMode i ⬝ᵥ (padLaplacian L *ᵥ largeCBiMode i) = L i i / 2 := by
  rw [dotProduct_padLaplacian_mulVec]
  simp only [dotProduct, Matrix.mulVec, largeCBiMode_inl, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [show -(Real.sqrt 2)⁻¹ * (L i i * -(Real.sqrt 2)⁻¹) = L i i * (Real.sqrt 2)⁻¹ ^ 2 by ring,
    inv_sqrt_two_sq]; ring

/-- Global upper bound `-2 * c + L i i / 2` for any single-node bidirectional attack. -/
theorem large_c_bi_upper (L : Matrix ι ι ℝ) (i : ι) (c : ℝ) :
    algConn (augBi L (singleAttackVec i c)) ≤ -2 * c + L i i / 2 := by
  refine (algConn_le_dotProduct (augBi L (singleAttackVec i c))
    (dotProduct_largeCBiMode i) (sum_largeCBiMode i)).trans_eq ?_
  rw [augBi_single, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_largeCBiMode_padLaplacian, dotProduct_largeCBiMode_attackMatBi]; ring

/-- Exact large-budget bidirectional asymptotic intercept `L i i / 2` for any matrix `L`. -/
theorem large_c_bi_tendsto (L : Matrix ι ι ℝ) (i : ι) :
    Tendsto (fun c : ℝ ↦ algConn (augBi L (singleAttackVec i c)) + 2 * c) atTop
      (𝓝 (L i i / 2)) := by
  have : Nontrivial (ι ⊕ Unit) := ⟨⟨Sum.inl i, Sum.inr (), Sum.inl_ne_inr⟩⟩
  have h := tendsto_algConn_smul_add_sub_atTop (attackMatBi i) (padLaplacian L)
    (dotProduct_largeCBiMode i) (sum_largeCBiMode i) (dotProduct_largeCBiMode_attackMatBi i)
    (fun w _ hw ↦ largeCBiMode_orth_symPart_attackMatBi i hw) (by norm_num : (0 : ℝ) < 2)
    (fun w _ hw ↦ attackMatBi_gap_on_orth i hw)
  rw [dotProduct_largeCBiMode_padLaplacian] at h
  exact h.congr fun c ↦ by rw [augBi_single, add_comm (c • attackMatBi i) (padLaplacian L)]; ring

/-- Eventual optimality of lowest-indegree targeting in the large-budget bidirectional limit. -/
theorem large_c_bi_lowest_indegree_optimal (L : Matrix ι ι ℝ) {i j : ι} (h : L i i < L j j) :
    ∀ᶠ c : ℝ in atTop,
      algConn (augBi L (singleAttackVec i c)) < algConn (augBi L (singleAttackVec j c)) :=
  eventually_lt_of_tendsto_add_linear (large_c_bi_tendsto L i) (large_c_bi_tendsto L j)
    (by linarith)

end LargeCBidirectional

section LargeCUnidirectional

/-- Finite-size scaling factor $s(N) = \sqrt{2 N / (N + 1)}$ for unidirectional attacks. -/
noncomputable def uniScale (N : ℕ) : ℝ := Real.sqrt (2 * (N : ℝ) / ((N : ℝ) + 1))
lemma uniScale_def (N : ℕ) : uniScale N = Real.sqrt (2 * (N : ℝ) / ((N : ℝ) + 1)) := by rfl

/-- Exact leading large-budget unidirectional slope $-(1 + s(N)) / 2$ on an $N$-node network. -/
noncomputable def uniSlope (N : ℕ) : ℝ := -((1 + uniScale N) / 2)
lemma uniSlope_def (N : ℕ) : uniSlope N = -((1 + uniScale N) / 2) := by rfl

lemma uniScale_sq (N : ℕ) : uniScale N ^ 2 = 2 * (N : ℝ) / ((N : ℝ) + 1) :=
  Real.sq_sqrt (by positivity)

lemma one_le_uniScale {N : ℕ} (hN : 1 ≤ N) : 1 ≤ uniScale N := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  simpa [uniScale_def] using Real.sqrt_le_sqrt
    (show (1 : ℝ) ≤ 2 * (N : ℝ) / ((N : ℝ) + 1) by rw [one_le_div (by positivity)]; linarith)

lemma uniScale_lt_sqrt_two (N : ℕ) : uniScale N < Real.sqrt 2 :=
  Real.sqrt_lt_sqrt (by positivity) (by rw [div_lt_iff₀ (by positivity)]; linarith)

private lemma uni_beta_eq (N : ℕ) :
    -(((N : ℝ) + 1) * Real.sqrt (uniScale N * (1 + uniScale N)))⁻¹ =
      ((uniScale N ^ 2 - 2) / 2) / Real.sqrt (uniScale N * (1 + uniScale N)) := by
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  have hinv : ((N : ℝ) + 1)⁻¹ = (2 - uniScale N ^ 2) / 2 := by rw [uniScale_sq]; field_simp; ring
  rw [mul_inv, hinv]; ring

variable {ι : Type*} [Fintype ι]

/-- Exact large-budget unidirectional asymptotic intercept for base Laplacian `L` and node `i`. -/
noncomputable def uniIntercept (L : Matrix ι ι ℝ) (i : ι) : ℝ :=
  let N := Fintype.card ι; let s := uniScale N
  ((1 + s / 2) / (s * (1 + s))) * ((1 + s / 2) * L i i - (∑ k : ι, L k i) / ((N : ℝ) + 1))
lemma uniIntercept_def (L : Matrix ι ι ℝ) (i : ι) : uniIntercept L i =
    let N := Fintype.card ι; let s := uniScale N
    ((1 + s / 2) / (s * (1 + s))) * ((1 + s / 2) * L i i - (∑ k : ι, L k i) / ((N : ℝ) + 1)) := by
  rfl

/-- Unit transverse eigenvector of the projected unidirectional attack matrix for `uniSlope N`. -/
noncomputable def largeCUniMode [DecidableEq ι] (i : ι) : ι ⊕ Unit → ℝ :=
  let N : ℝ := Fintype.card ι; let s : ℝ := uniScale (Fintype.card ι)
  let D : ℝ := Real.sqrt (s * (1 + s))
  Sum.elim (fun j ↦ -((N + 1) * D)⁻¹ + if j = i then (1 + s / 2) / D else 0)
    (fun _ ↦ ((s ^ 2 - s - 2) / 2) / D)
lemma largeCUniMode_def [DecidableEq ι] (i : ι) : largeCUniMode i =
    let N : ℝ := Fintype.card ι; let s : ℝ := uniScale (Fintype.card ι)
    let D : ℝ := Real.sqrt (s * (1 + s))
    Sum.elim (fun j ↦ -((N + 1) * D)⁻¹ + if j = i then (1 + s / 2) / D else 0)
      (fun _ ↦ ((s ^ 2 - s - 2) / 2) / D) := by rfl
@[simp] lemma largeCUniMode_inl [DecidableEq ι] (i j : ι) :
    largeCUniMode i (Sum.inl j) =
      -(((Fintype.card ι : ℝ) + 1) *
          Real.sqrt (uniScale (Fintype.card ι) * (1 + uniScale (Fintype.card ι))))⁻¹ +
        if j = i then (1 + uniScale (Fintype.card ι) / 2) /
          Real.sqrt (uniScale (Fintype.card ι) * (1 + uniScale (Fintype.card ι))) else 0 := by rfl
@[simp] lemma largeCUniMode_inr [DecidableEq ι] (i : ι) (u : Unit) :
    largeCUniMode i (Sum.inr u) =
      ((uniScale (Fintype.card ι) ^ 2 - uniScale (Fintype.card ι) - 2) / 2) /
        Real.sqrt (uniScale (Fintype.card ι) * (1 + uniScale (Fintype.card ι))) := by rfl

private lemma largeCUniMode_inl_self [DecidableEq ι] (i : ι) :
    largeCUniMode i (Sum.inl i) =
      (uniScale (Fintype.card ι) * (uniScale (Fintype.card ι) + 1) / 2) /
        Real.sqrt (uniScale (Fintype.card ι) * (1 + uniScale (Fintype.card ι))) := by
  rw [largeCUniMode_inl, uni_beta_eq]; simp only [↓reduceIte]; ring

private lemma dotProduct_largeCUniMode_eq [DecidableEq ι] (i : ι) (v : ι ⊕ Unit → ℝ) :
    largeCUniMode i ⬝ᵥ v =
      -(((Fintype.card ι : ℝ) + 1) *
          Real.sqrt (uniScale (Fintype.card ι) * (1 + uniScale (Fintype.card ι))))⁻¹ *
        (∑ k : ι ⊕ Unit, v k) +
      ((1 + uniScale (Fintype.card ι) / 2) * v (Sum.inl i) -
        (uniScale (Fintype.card ι) / 2) * v (Sum.inr ())) /
        Real.sqrt (uniScale (Fintype.card ι) * (1 + uniScale (Fintype.card ι))) := by
  set N : ℕ := Fintype.card ι; set s : ℝ := uniScale N; set D : ℝ := Real.sqrt (s * (1 + s))
  set β : ℝ := -(((N : ℝ) + 1) * D)⁻¹
  have hinr : ((s ^ 2 - s - 2) / 2) / D = β - (s / 2) / D := by
    rw [show β = ((s ^ 2 - 2) / 2) / D from uni_beta_eq N]; ring
  simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    largeCUniMode_inl, largeCUniMode_inr]
  change (∑ j : ι, (β + if j = i then (1 + s / 2) / D else 0) * v (Sum.inl j)) +
      (((s ^ 2 - s - 2) / 2) / D) * v (Sum.inr ()) =
    β * ((∑ j : ι, v (Sum.inl j)) + v (Sum.inr ())) +
      ((1 + s / 2) * v (Sum.inl i) - (s / 2) * v (Sum.inr ())) / D
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hinr]; ring

lemma sum_largeCUniMode [DecidableEq ι] (i : ι) : ∑ k : ι ⊕ Unit, largeCUniMode i k = 0 := by
  have h := dotProduct_largeCUniMode_eq i (fun _ ↦ 1)
  have h1 : largeCUniMode i ⬝ᵥ (fun _ ↦ 1) = ∑ k : ι ⊕ Unit, largeCUniMode i k := by
    simp [dotProduct]
  have h2 : ∑ _ : ι ⊕ Unit, (1 : ℝ) = (Fintype.card ι : ℝ) + 1 := by simp
  rw [h1, h2] at h; rw [h, mul_inv]
  have hN1 : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

lemma dotProduct_largeCUniMode [DecidableEq ι] (i : ι) :
    largeCUniMode i ⬝ᵥ largeCUniMode i = 1 := by
  set s : ℝ := uniScale (Fintype.card ι); set D : ℝ := Real.sqrt (s * (1 + s))
  have hs : 1 ≤ s := one_le_uniScale (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hD2 : D ^ 2 = s * (1 + s) := Real.sq_sqrt (by positivity)
  have hD_ne : D ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [dotProduct_largeCUniMode_eq, sum_largeCUniMode, mul_zero, zero_add,
    largeCUniMode_inl_self, largeCUniMode_inr]
  change ((1 + s / 2) * ((s * (s + 1) / 2) / D) - (s / 2) * (((s ^ 2 - s - 2) / 2) / D)) / D = 1
  have hs1 : s * (1 + s) ≠ 0 := by positivity
  rw [show ((1 + s / 2) * ((s * (s + 1) / 2) / D) - (s / 2) * (((s ^ 2 - s - 2) / 2) / D)) / D =
      (s * (1 + s)) / D ^ 2 by field_simp; ring, hD2, div_self hs1]

/-- Eigenvector-up-to-constant identity for `symPart (attackMatUni i)` on `largeCUniMode i`. -/
theorem symPart_attackMatUni_mulVec_largeCUniMode [DecidableEq ι] (i : ι) (k : ι ⊕ Unit) :
    (symPart (attackMatUni i) *ᵥ largeCUniMode i) k =
      uniSlope (Fintype.card ι) * largeCUniMode i k +
        (-uniSlope (Fintype.card ι) *
          -(((Fintype.card ι : ℝ) + 1) *
            Real.sqrt (uniScale (Fintype.card ι) * (1 + uniScale (Fintype.card ι))))⁻¹) := by
  cases k with
  | inl j =>
    have hrow : (symPart (attackMatUni i) *ᵥ largeCUniMode i) (Sum.inl j) =
        if j = i then -largeCUniMode i (Sum.inl i) + largeCUniMode i (Sum.inr ()) / 2 else 0 := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, symPart_apply, attackMatUni_inl_inl, attackMatUni_inl_inr,
        attackMatUni_inr_inl]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, add_zero]
        rw [Finset.sum_eq_single j]
        · simp; ring
        · intro r _ hrj; simp [hrj, Ne.symm hrj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · simp only [hji, ↓reduceIte, mul_zero, zero_mul, add_zero]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hjr : j = r
        · subst hjr; simp [hji]
        · simp [hjr, Ne.symm hjr]
    rw [hrow]; by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]
      rw [largeCUniMode_inl_self, largeCUniMode_inr, uniSlope_def, uni_beta_eq]; ring
    · simp only [hji, ↓reduceIte, largeCUniMode_inl]; ring
  | inr u =>
    have hrow : (symPart (attackMatUni i) *ᵥ largeCUniMode i) (Sum.inr u) =
        largeCUniMode i (Sum.inl i) / 2 := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, symPart_apply, attackMatUni_inr_inl, attackMatUni_inl_inr,
        attackMatUni_inr_inr, zero_add, add_zero, mul_zero, mul_ite, mul_one, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [hrow, largeCUniMode_inl_self, largeCUniMode_inr, uniSlope_def, uni_beta_eq]; ring

private lemma dotProduct_largeCUniMode_symPart_attackMatUni [DecidableEq ι] (i : ι)
    {w : ι ⊕ Unit → ℝ} (hw0 : ∑ k : ι ⊕ Unit, w k = 0) :
    largeCUniMode i ⬝ᵥ (symPart (attackMatUni i) *ᵥ w) =
      uniSlope (Fintype.card ι) * (largeCUniMode i ⬝ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_symPart _).eq]
  have h1 : (symPart (attackMatUni i) *ᵥ largeCUniMode i) ⬝ᵥ w =
      uniSlope (Fintype.card ι) * (largeCUniMode i ⬝ᵥ w) +
        (-uniSlope (Fintype.card ι) *
          -(((Fintype.card ι : ℝ) + 1) *
            Real.sqrt (uniScale (Fintype.card ι) * (1 + uniScale (Fintype.card ι))))⁻¹) *
          ∑ k : ι ⊕ Unit, w k := by
    simp only [dotProduct, symPart_attackMatUni_mulVec_largeCUniMode, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, hw0]; ring

lemma dotProduct_largeCUniMode_attackMatUni [DecidableEq ι] (i : ι) :
    largeCUniMode i ⬝ᵥ (attackMatUni i *ᵥ largeCUniMode i) = uniSlope (Fintype.card ι) := by
  rw [← dotProduct_symPart_mulVec,
    dotProduct_largeCUniMode_symPart_attackMatUni i (sum_largeCUniMode i),
    dotProduct_largeCUniMode, mul_one]

lemma largeCUniMode_orth_symPart_attackMatUni [DecidableEq ι] (i : ι) {w : ι ⊕ Unit → ℝ}
    (hw0 : ∑ k : ι ⊕ Unit, w k = 0) (hw : largeCUniMode i ⬝ᵥ w = 0) :
    largeCUniMode i ⬝ᵥ (symPart (attackMatUni i) *ᵥ w) = 0 := by
  rw [dotProduct_largeCUniMode_symPart_attackMatUni i hw0, hw, mul_zero]

lemma attackMatUni_gap_on_orth [DecidableEq ι] (i : ι) {w : ι ⊕ Unit → ℝ}
    (hw0 : ∑ k : ι ⊕ Unit, w k = 0) (hw : largeCUniMode i ⬝ᵥ w = 0) :
    (uniSlope (Fintype.card ι) + -uniSlope (Fintype.card ι)) * (w ⬝ᵥ w) ≤
      w ⬝ᵥ (attackMatUni i *ᵥ w) := by
  set s : ℝ := uniScale (Fintype.card ι); set D : ℝ := Real.sqrt (s * (1 + s))
  have hs : 1 ≤ s := one_le_uniScale (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hs_pos : 0 < s := by linarith
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hsplit := dotProduct_largeCUniMode_eq i w
  rw [hw, hw0, mul_zero, zero_add] at hsplit
  have hrel : (1 + s / 2) * w (Sum.inl i) - (s / 2) * w (Sum.inr ()) = 0 :=
    (div_eq_zero_iff.mp hsplit.symm).resolve_right hD_pos.ne'
  have hwr : w (Sum.inr ()) = (1 + 2 / s) * w (Sum.inl i) := by
    have h1 : (s / 2) * w (Sum.inr ()) = (1 + s / 2) * w (Sum.inl i) := by linarith
    have hs_ne : s ≠ 0 := hs_pos.ne'
    calc w (Sum.inr ()) = (2 / s) * ((s / 2) * w (Sum.inr ())) := by field_simp
      _ = (1 + 2 / s) * w (Sum.inl i) := by rw [h1]; field_simp; ring
  rw [add_neg_cancel, zero_mul, dotProduct_attackMatUni_mulVec, hwr,
    show -(w (Sum.inl i) ^ 2) + w (Sum.inl i) * ((1 + 2 / s) * w (Sum.inl i)) =
      (2 / s) * w (Sum.inl i) ^ 2 by ring]; positivity

lemma dotProduct_largeCUniMode_padLaplacian [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : IsZeroRowSum L) (i : ι) :
    largeCUniMode i ⬝ᵥ (padLaplacian L *ᵥ largeCUniMode i) = uniIntercept L i := by
  set N : ℕ := Fintype.card ι; set s : ℝ := uniScale N; set D : ℝ := Real.sqrt (s * (1 + s))
  have hs : 1 ≤ s := one_le_uniScale (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hD2 : D ^ 2 = s * (1 + s) := Real.sq_sqrt (by positivity)
  have hD_ne : D ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  set β : ℝ := -(((N : ℝ) + 1) * D)⁻¹; set γ : ℝ := (1 + s / 2) / D
  have hmul_inl : ∀ k : ι, (padLaplacian L *ᵥ largeCUniMode i) (Sum.inl k) = L k i * γ := fun k ↦ by
    have hrow : ∑ j : ι, L k j * β = 0 := by
      rw [← Finset.sum_mul, (isZeroRowSum_def L).mp hL k, zero_mul]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, padLaplacian_inl_inl, padLaplacian_inl_inr, zero_mul, add_zero,
      largeCUniMode_inl]
    change ∑ j : ι, L k j * (β + if j = i then γ else 0) = L k i * γ
    simp only [mul_add, Finset.sum_add_distrib, hrow, zero_add, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hmul_inr : (padLaplacian L *ᵥ largeCUniMode i) (Sum.inr ()) = 0 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [dotProduct_largeCUniMode_eq, uniIntercept_def]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, hmul_inr, add_zero]
  simp_rw [hmul_inl]; rw [← Finset.sum_mul]
  change β * ((∑ k : ι, L k i) * γ) + ((1 + s / 2) * (L i i * γ) - (s / 2) * 0) / D =
    ((1 + s / 2) / (s * (1 + s))) * ((1 + s / 2) * L i i - (∑ k : ι, L k i) / ((N : ℝ) + 1))
  simp only [β, γ]; rw [← hD2]; have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Exact finite-$N$ global upper bound for a unidirectional attack on a zero-row-sum Laplacian. -/
theorem large_c_uni_upper [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : IsZeroRowSum L) (i : ι)
    (c : ℝ) : algConn (augUni L (singleAttackVec i c)) ≤
      c * uniSlope (Fintype.card ι) + uniIntercept L i := by
  refine (algConn_le_dotProduct (augUni L (singleAttackVec i c))
    (dotProduct_largeCUniMode i) (sum_largeCUniMode i)).trans_eq ?_
  rw [augUni_single, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_largeCUniMode_padLaplacian hL, dotProduct_largeCUniMode_attackMatUni]
  ring

/-- Exact finite-$N$ large-budget unidirectional asymptotic intercept `uniIntercept L i`. -/
theorem large_c_uni_tendsto [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : IsZeroRowSum L) (i : ι) :
    Tendsto (fun c : ℝ ↦ algConn (augUni L (singleAttackVec i c)) -
        c * uniSlope (Fintype.card ι)) atTop (𝓝 (uniIntercept L i)) := by
  have : Nontrivial (ι ⊕ Unit) := ⟨⟨Sum.inl i, Sum.inr (), Sum.inl_ne_inr⟩⟩
  have hΔ : 0 < -uniSlope (Fintype.card ι) := by
    rw [uniSlope_def]; linarith [one_le_uniScale (Fintype.card_pos_iff.mpr ⟨i⟩)]
  have h := tendsto_algConn_smul_add_sub_atTop (attackMatUni i) (padLaplacian L)
    (dotProduct_largeCUniMode i) (sum_largeCUniMode i) (dotProduct_largeCUniMode_attackMatUni i)
    (fun w hw0 hw ↦ largeCUniMode_orth_symPart_attackMatUni i hw0 hw) hΔ
    (fun w hw0 hw ↦ attackMatUni_gap_on_orth i hw0 hw)
  rw [dotProduct_largeCUniMode_padLaplacian hL] at h
  exact h.congr fun c ↦ by rw [augUni_single, add_comm (c • attackMatUni i) (padLaplacian L)]

/-- On a weight-balanced Laplacian, `uniIntercept L i` is proportional to the degree `L i i`. -/
theorem uniIntercept_of_isBalanced {L : Matrix ι ι ℝ} (hL : IsBalanced L) (i : ι) :
    uniIntercept L i =
      ((1 + uniScale (Fintype.card ι) / 2) ^ 2 /
        (uniScale (Fintype.card ι) * (1 + uniScale (Fintype.card ι)))) * L i i := by
  rw [uniIntercept_def]; dsimp only; rw [((isBalanced_def L).mp hL).2 i, zero_div, sub_zero]; ring

/-- Eventual lowest-degree optimality for unidirectional attacks on weight-balanced digraphs. -/
theorem large_c_uni_lowest_degree_optimal_of_isBalanced [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : IsBalanced L) {i j : ι} (h : L i i < L j j) :
    ∀ᶠ c : ℝ in atTop,
      algConn (augUni L (singleAttackVec i c)) < algConn (augUni L (singleAttackVec j c)) := by
  have hs : 1 ≤ uniScale (Fintype.card ι) := one_le_uniScale (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hinter : uniIntercept L i < uniIntercept L j := by
    rw [uniIntercept_of_isBalanced hL i, uniIntercept_of_isBalanced hL j]
    exact mul_lt_mul_of_pos_left h (by positivity)
  have hrow := ((isBalanced_def L).mp hL).1
  exact eventually_lt_of_tendsto_add_linear (m := -uniSlope (Fintype.card ι))
    ((large_c_uni_tendsto hrow i).congr fun c ↦ by ring)
    ((large_c_uni_tendsto hrow j).congr fun c ↦ by ring) hinter

lemma tendsto_uniScale_atTop : Tendsto uniScale atTop (𝓝 (Real.sqrt 2)) := by
  have hnat : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h0 : Tendsto (fun N : ℕ ↦ 2 - 2 / ((N : ℝ) + 1)) atTop (𝓝 (2 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hnat)
  rw [sub_zero] at h0
  have harg : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 2) :=
    h0.congr fun N ↦ by have hN : (N : ℝ) + 1 ≠ 0 := by positivity
                        field_simp; ring
  exact ((Real.continuous_sqrt.tendsto 2).comp harg).congr fun _ ↦ rfl

/-- As $N \to \infty$, `uniSlope N` converges to $-(1 + \sqrt{2}) / 2$. -/
theorem tendsto_uniSlope_atTop : Tendsto uniSlope atTop (𝓝 (-((1 + Real.sqrt 2) / 2))) :=
  (((tendsto_const_nhds.add tendsto_uniScale_atTop).div_const 2).neg).congr fun _ ↦ rfl

/-- As $N \to \infty$, the balanced unidirectional degree coefficient tends to
$(2 + \sqrt{2}) / 4$. -/
theorem tendsto_uniBalancedCoeff_atTop :
    Tendsto (fun N : ℕ ↦ (1 + uniScale N / 2) ^ 2 / (uniScale N * (1 + uniScale N)))
      atTop (𝓝 ((2 + Real.sqrt 2) / 4)) := by
  have hnum : Tendsto (fun N : ℕ ↦ (1 + uniScale N / 2) ^ 2) atTop
      (𝓝 ((1 + Real.sqrt 2 / 2) ^ 2)) :=
    (tendsto_const_nhds.add (tendsto_uniScale_atTop.div_const 2)).pow 2
  have hden : Tendsto (fun N : ℕ ↦ uniScale N * (1 + uniScale N)) atTop
      (𝓝 (Real.sqrt 2 * (1 + Real.sqrt 2))) :=
    tendsto_uniScale_atTop.mul (tendsto_const_nhds.add tendsto_uniScale_atTop)
  have hlim := hnum.div hden (by positivity)
  have heq : (1 + Real.sqrt 2 / 2) ^ 2 / (Real.sqrt 2 * (1 + Real.sqrt 2)) =
      (2 + Real.sqrt 2) / 4 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; nlinarith [hsq]
  rwa [heq] at hlim

end LargeCUnidirectional

section ErrataCounterexamples

/-- On $K_2$ (balanced, `algConn = 2`), the small-budget unidirectional and bidirectional
derivatives are `-1/2 ≠ -0.1` and `-3/2 ≠ -1.1`. -/
theorem erratum4_small_c_k2 :
    let L : Matrix (Fin 2) (Fin 2) ℝ := (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ
    IsBalanced L ∧ algConn L = 2 ∧
      Tendsto (fun c : ℝ ↦ algConn (augUni L (singleAttackVec (0 : Fin 2) c)) / c)
        (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ))) ∧ (-(1 / 2 : ℝ) ≠ -0.1) ∧
      Tendsto (fun c : ℝ ↦ algConn (augBi L (singleAttackVec (0 : Fin 2) c)) / c)
        (𝓝[>] 0) (𝓝 (-(3 / 2 : ℝ))) ∧ (-(3 / 2 : ℝ) ≠ -1.1) := by
  intro L
  have hbal : IsBalanced L := isBalanced_of_isSymm (by
    ext i j; simpa only [Matrix.transpose_apply, Matrix.conjTranspose_apply, star_trivial] using
      congr_fun (congr_fun ((⊤ : SimpleGraph (Fin 2)).isHermitian_lapMatrix ℝ).eq i) j)
    (isZeroRowSum_lapMatrix _)
  have hconn : algConn L = 2 := by
    rw [algConn_lapMatrix_eq_simpleGraph,
      ← SimpleGraph.ascLapEigenvalue_one_eq_algebraicConnectivity]
    exact SimpleGraph.ascLapEigenvalue_top_fin_two_one
  have huni := small_c_uni_tendsto hbal (by linarith) (0 : Fin 2)
  have hbi := small_c_bi_tendsto hbal (by linarith) (0 : Fin 2)
  rw [show -((Fintype.card (Fin 2) : ℝ)⁻¹) = -(1 / 2 : ℝ) by norm_num] at huni
  rw [show -(((Fintype.card (Fin 2) : ℝ) + 1) / (Fintype.card (Fin 2) : ℝ)) = -(3 / 2 : ℝ) by
    norm_num] at hbi
  exact ⟨hbal, hconn, huni, by norm_num, hbi, by norm_num⟩

/-- Unnormalized vector $[\sqrt{2} + 1, 0, -1]^\top \in \mathbb{R}^3$ for $N = 2$. -/
noncomputable def paperLargeCUniVec : Fin 2 ⊕ Unit → ℝ :=
  Sum.elim ![Real.sqrt 2 + 1, 0] (fun _ ↦ (-1 : ℝ))
lemma paperLargeCUniVec_def :
    paperLargeCUniVec = Sum.elim ![Real.sqrt 2 + 1, 0] (fun _ ↦ (-1 : ℝ)) := by rfl

/-- `paperLargeCUniVec` fails both zero-sum transversality and unit normalization. -/
theorem erratum5_paper_eigenvector_not_transverse :
    (∑ k : Fin 2 ⊕ Unit, paperLargeCUniVec k = Real.sqrt 2) ∧
      (∑ k : Fin 2 ⊕ Unit, paperLargeCUniVec k ≠ 0) ∧
      (paperLargeCUniVec ⬝ᵥ paperLargeCUniVec = 4 + 2 * Real.sqrt 2) ∧
      (paperLargeCUniVec ⬝ᵥ paperLargeCUniVec ≠ 1) := by
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsum : ∑ k : Fin 2 ⊕ Unit, paperLargeCUniVec k = Real.sqrt 2 := by
    simp [paperLargeCUniVec_def, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hdot : paperLargeCUniVec ⬝ᵥ paperLargeCUniVec = 4 + 2 * Real.sqrt 2 := by
    simp only [paperLargeCUniVec_def, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one]; nlinarith [hsq]
  exact ⟨hsum, by linarith, hdot, by linarith⟩

/-- For every `N ≥ 1`, `uniSlope N > -(√2 + 1) / 2` and `(2 + √2) / 4 ≠ 3 + 2√2`. -/
theorem erratum5_uni_slope_and_balanced_coeff_ne_paper :
    (∀ N : ℕ, 1 ≤ N → -((Real.sqrt 2 + 1) / 2) < uniSlope N) ∧
      ((2 + Real.sqrt 2) / 4 ≠ 3 + 2 * Real.sqrt 2) :=
  ⟨fun N _ ↦ by rw [uniSlope_def]; linarith [uniScale_lt_sqrt_two N],
    by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩

/-- Three-node strongly connected positive-weight adjacency matrix with non-balanced Laplacian. -/
def erratum5Adj : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![1, 0, 1], ![9, 0, 0]]
lemma erratum5Adj_def : erratum5Adj = ![![0, 1, 0], ![1, 0, 1], ![9, 0, 0]] := by rfl

/-- Out-Laplacian `erratum5Adj.outLaplacian` with diagonal entries `1, 2, 9`. -/
def erratum5Lap : Matrix (Fin 3) (Fin 3) ℝ := erratum5Adj.outLaplacian
lemma erratum5Lap_def : erratum5Lap = erratum5Adj.outLaplacian := by rfl

lemma erratum5Adj_isNonnegWeightMatrix : erratum5Adj.IsNonnegWeightMatrix := by
  rw [Matrix.isNonnegWeightMatrix_iff]; intro i j
  fin_cases i <;> fin_cases j <;> simp [erratum5Adj_def]

lemma erratum5Adj_isStronglyConnected : erratum5Adj.IsStronglyConnected := by
  rw [Matrix.isStronglyConnected_iff]
  have e : ∀ {a b : Fin 3}, 0 < erratum5Adj a b → erratum5Adj.supportDigraph.Adj a b :=
    fun h ↦ (Matrix.supportDigraph_adj _ _ _).mpr h
  have h01 := e (a := 0) (b := 1) (by norm_num [erratum5Adj_def])
  have h10 := e (a := 1) (b := 0) (by norm_num [erratum5Adj_def])
  have h12 := e (a := 1) (b := 2) (by norm_num [erratum5Adj_def])
  have h20 := e (a := 2) (b := 0) (by norm_num [erratum5Adj_def])
  intro i j; fin_cases i <;> fin_cases j
  · exact .refl
  · exact .single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact .single h10
  · exact .refl
  · exact .single h12
  · exact .single h20
  · exact (Relation.ReflTransGen.single h20).tail h01
  · exact .refl

lemma erratum5Lap_isZeroRowSum : IsZeroRowSum erratum5Lap :=
  isZeroRowSum_outLaplacian erratum5Adj

/-- On `erratum5Adj`, node `1` has strictly larger indegree than node `0`, yet strictly smaller
large-budget unidirectional asymptotic intercept. -/
theorem erratum5_uniIntercept_lt :
    erratum5Lap 0 0 < erratum5Lap 1 1 ∧
      uniIntercept erratum5Lap 1 < uniIntercept erratum5Lap 0 := by
  have hd0 : erratum5Lap 0 0 = 1 := by
    rw [erratum5Lap_def, Matrix.outLaplacian_diag, Matrix.outWeight_def, Fin.sum_univ_three]
    simp [erratum5Adj_def]
  have hd1 : erratum5Lap 1 1 = 2 := by
    rw [erratum5Lap_def, Matrix.outLaplacian_diag, Matrix.outWeight_def, Fin.sum_univ_three]
    simp [erratum5Adj_def]; norm_num
  have hc0 : ∑ k : Fin 3, erratum5Lap k 0 = -9 := by
    simp only [Fin.sum_univ_three, erratum5Lap_def, Matrix.outLaplacian_apply, Matrix.outWeight_def]
    simp [erratum5Adj_def]
  have hc1 : ∑ k : Fin 3, erratum5Lap k 1 = 1 := by
    simp only [Fin.sum_univ_three, erratum5Lap_def, Matrix.outLaplacian_apply, Matrix.outWeight_def]
    simp [erratum5Adj_def]
  refine ⟨by rw [hd0, hd1]; norm_num, ?_⟩
  rw [uniIntercept_def, uniIntercept_def]; dsimp only; rw [Fintype.card_fin, hd0, hd1, hc0, hc1]
  set s : ℝ := uniScale 3
  have hs1 : 1 ≤ s := one_le_uniScale (by decide : 1 ≤ 3)
  have hlt : s < 3 := (uniScale_lt_sqrt_two 3).trans (by
    have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < 9)
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h)
  refine mul_lt_mul_of_pos_left ?_ (by positivity); norm_num; linarith

/-- Counterexample to pure indegree ordering on general digraphs under large-budget unidirectional
attacks: on `erratum5Adj`, targeting node `1` (indegree `2 > 1`) yields strictly smaller
algebraic connectivity than targeting node `0` for all sufficiently large budgets `c`. -/
theorem erratum5_nonbalanced_higher_indegree_more_vulnerable :
    erratum5Adj.IsNonnegWeightMatrix ∧ erratum5Adj.IsStronglyConnected ∧
      IsZeroRowSum erratum5Lap ∧ erratum5Lap 0 0 < erratum5Lap 1 1 ∧
      ∀ᶠ c : ℝ in atTop,
        algConn (augUni erratum5Lap (singleAttackVec (1 : Fin 3) c)) <
          algConn (augUni erratum5Lap (singleAttackVec (0 : Fin 3) c)) := by
  obtain ⟨hdiag, hinter⟩ := erratum5_uniIntercept_lt
  exact ⟨erratum5Adj_isNonnegWeightMatrix, erratum5Adj_isStronglyConnected,
    erratum5Lap_isZeroRowSum, hdiag,
    eventually_lt_of_tendsto_add_linear (m := -uniSlope (Fintype.card (Fin 3)))
      ((large_c_uni_tendsto erratum5Lap_isZeroRowSum 1).congr fun c ↦ by ring)
      ((large_c_uni_tendsto erratum5Lap_isZeroRowSum 0).congr fun c ↦ by ring) hinter⟩

end ErrataCounterexamples

end Papers.arxiv_2502_08552
