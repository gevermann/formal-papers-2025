module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "A Universal Space of
   Arithmetic Functions:The Banach--Hilbert Hybrid Space U", arXiv:2510.00008 (v1),
   https://arxiv.org/abs/2510.00008. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Logarithmically Weighted Space of Arithmetic Functions

This module formalizes Section 3 of Es-said En-naoui, *A Universal Space of Arithmetic Functions:
The Banach--Hilbert Hybrid Space U* (`arXiv:2510.00008v1`):

* The logarithmic weight `logWeight n = Real.log (2 + n)` and its positivity and monotonicity
  bounds.
* The logarithmically weighted space `LogWeightedSpaceU 𝕜` of `𝕜`-valued arithmetic functions
  (`𝕜 = ℝ` or `ℂ`) satisfying `sup_n ‖f n‖ / log (2 + n) < ∞`.
* Proposition 3.1: the real and complex vector space structures on `LogWeightedSpaceU 𝕜`.
* Proposition 3.2: the norm `‖f‖ = ⨆ n, ‖f n‖ / logWeight n` making `LogWeightedSpaceU 𝕜` a
  normed space over `𝕜`.
* Proposition 3.3: completeness (`CompleteSpace (LogWeightedSpaceU 𝕜)`), making it a Banach
  space over `ℝ` and `ℂ`.
* Proposition 3.4: the truncation operator onto `finitelySupportedSubmodule 𝕜`, convergence of
  truncations and density for functions satisfying `‖f n‖ / logWeight n → 0` (characterizing the
  closure of finitely supported functions), together with a counterexample showing that universal
  density fails without decay.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2510_00008

/-! ### Logarithmic Weight -/

/-- The logarithmic weight `w(n) = log(2 + n)` used in the norm of `LogWeightedSpaceU`. -/
@[expose] noncomputable def logWeight (n : ℕ) : ℝ :=
  Real.log (2 + (n : ℝ))

theorem logWeight_def (n : ℕ) : logWeight n = Real.log (2 + (n : ℝ)) :=
  rfl

theorem logWeight_pos (n : ℕ) : 0 < logWeight n := by
  rw [logWeight_def]
  apply Real.log_pos
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

theorem logWeight_nonneg (n : ℕ) : 0 ≤ logWeight n :=
  (logWeight_pos n).le

theorem logWeight_ne_zero (n : ℕ) : logWeight n ≠ 0 :=
  (logWeight_pos n).ne'

theorem logWeight_ge_log_two (n : ℕ) : Real.log 2 ≤ logWeight n := by
  rw [logWeight_def]
  apply Real.log_le_log (by norm_num)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

theorem logWeight_ge_one_of_pos {n : ℕ} (hn : 0 < n) : 1 ≤ logWeight n := by
  rw [logWeight_def, ← Real.log_exp 1]
  apply Real.log_le_log (Real.exp_pos 1)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
  linarith

theorem logWeight_mono : Monotone logWeight := by
  intro m n hmn
  rw [logWeight_def, logWeight_def]
  apply Real.log_le_log (by positivity)
  have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  linarith

/-! ### The Logarithmically Weighted Space `LogWeightedSpaceU` -/

/-- Membership predicate for `LogWeightedSpaceU 𝕜`: the sequence `n ↦ ‖f n‖ / logWeight n` is
bounded above. -/
@[expose] def MemLogWeightedSpaceU {𝕜 : Type*} [RCLike 𝕜] (f : ArithmeticFunction 𝕜) : Prop :=
  BddAbove (Set.range fun n : ℕ ↦ ‖f n‖ / logWeight n)

theorem memLogWeightedSpaceU_def {𝕜 : Type*} [RCLike 𝕜] (f : ArithmeticFunction 𝕜) :
    MemLogWeightedSpaceU f ↔ BddAbove (Set.range fun n : ℕ ↦ ‖f n‖ / logWeight n) :=
  Iff.rfl

@[simp]
theorem memLogWeightedSpaceU_iff {𝕜 : Type*} [RCLike 𝕜] (f : ArithmeticFunction 𝕜) :
    MemLogWeightedSpaceU f ↔ BddAbove (Set.range fun n : ℕ ↦ ‖f n‖ / logWeight n) :=
  Iff.rfl

/-- The space of `𝕜`-valued arithmetic functions whose logarithmically weighted norms
`‖f n‖ / log(2 + n)` are bounded above. -/
structure LogWeightedSpaceU (𝕜 : Type*) [RCLike 𝕜] where
  /-- The underlying arithmetic function. -/
  toFun : ArithmeticFunction 𝕜
  /-- Boundedness of `n ↦ ‖toFun n‖ / logWeight n`. -/
  mem' : BddAbove (Set.range fun n : ℕ ↦ ‖toFun n‖ / logWeight n)

section BasicAPI

variable {𝕜 : Type*} [RCLike 𝕜]

instance : CoeOut (LogWeightedSpaceU 𝕜) (ArithmeticFunction 𝕜) where
  coe f := f.toFun

instance : FunLike (LogWeightedSpaceU 𝕜) ℕ 𝕜 where
  coe f n := f.toFun n
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact ArithmeticFunction.ext (congr_fun h)

@[simp]
theorem coe_mk (f : ArithmeticFunction 𝕜) (hf) :
    ((⟨f, hf⟩ : LogWeightedSpaceU 𝕜) : ArithmeticFunction 𝕜) = f :=
  rfl

@[simp]
theorem coe_apply (f : LogWeightedSpaceU 𝕜) (n : ℕ) :
    ((f : ArithmeticFunction 𝕜) : ℕ → 𝕜) n = f n :=
  rfl

@[simp]
theorem map_zero (f : LogWeightedSpaceU 𝕜) : f 0 = 0 :=
  ArithmeticFunction.map_zero

@[ext]
theorem LogWeightedSpaceU.ext ⦃f g : LogWeightedSpaceU 𝕜⦄ (h : ∀ n, f n = g n) : f = g :=
  DFunLike.ext f g h

theorem bddAbove_div_logWeight (f : LogWeightedSpaceU 𝕜) :
    BddAbove (Set.range fun n : ℕ ↦ ‖f n‖ / logWeight n) :=
  f.mem'

theorem LogWeightedSpaceU.coe_memLogWeightedSpaceU (f : LogWeightedSpaceU 𝕜) :
    MemLogWeightedSpaceU (f : ArithmeticFunction 𝕜) :=
  f.mem'

/-- Construct an element of `LogWeightedSpaceU 𝕜` from an arithmetic function satisfying
`MemLogWeightedSpaceU`. -/
@[expose] def LogWeightedSpaceU.ofMem (f : ArithmeticFunction 𝕜) (hf : MemLogWeightedSpaceU f) :
    LogWeightedSpaceU 𝕜 :=
  ⟨f, hf⟩

@[simp]
theorem coe_ofMem (f : ArithmeticFunction 𝕜) (hf : MemLogWeightedSpaceU f) :
    ((LogWeightedSpaceU.ofMem f hf : LogWeightedSpaceU 𝕜) : ArithmeticFunction 𝕜) = f :=
  rfl

@[simp]
theorem ofMem_apply (f : ArithmeticFunction 𝕜) (hf : MemLogWeightedSpaceU f) (n : ℕ) :
    LogWeightedSpaceU.ofMem f hf n = f n :=
  rfl

end BasicAPI

/-! ### Proposition 3.1: Vector Space Structure -/

section VectorSpace

variable {𝕜 : Type*} [RCLike 𝕜]

theorem memLogWeightedSpaceU_zero : MemLogWeightedSpaceU (0 : ArithmeticFunction 𝕜) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp

theorem memLogWeightedSpaceU_add {f g : ArithmeticFunction 𝕜}
    (hf : MemLogWeightedSpaceU f) (hg : MemLogWeightedSpaceU g) :
    MemLogWeightedSpaceU (f + g) := by
  rcases hf with ⟨Cf, hCf⟩
  rcases hg with ⟨Cg, hCg⟩
  refine ⟨Cf + Cg, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 : ‖f n‖ / logWeight n ≤ Cf := hCf ⟨n, rfl⟩
  have h2 : ‖g n‖ / logWeight n ≤ Cg := hCg ⟨n, rfl⟩
  calc
    ‖(f + g) n‖ / logWeight n ≤ (‖f n‖ + ‖g n‖) / logWeight n :=
      div_le_div_of_nonneg_right (norm_add_le (f n) (g n)) (logWeight_nonneg n)
    _ = ‖f n‖ / logWeight n + ‖g n‖ / logWeight n := add_div _ _ _
    _ ≤ Cf + Cg := add_le_add h1 h2

theorem memLogWeightedSpaceU_neg {f : ArithmeticFunction 𝕜} (hf : MemLogWeightedSpaceU f) :
    MemLogWeightedSpaceU (-f) := by
  rcases hf with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  have hneg : (-f) n = -f n := rfl
  rw [hneg, norm_neg]
  exact hC ⟨n, rfl⟩

theorem memLogWeightedSpaceU_sub {f g : ArithmeticFunction 𝕜}
    (hf : MemLogWeightedSpaceU f) (hg : MemLogWeightedSpaceU g) :
    MemLogWeightedSpaceU (f - g) := by
  rw [sub_eq_add_neg]
  exact memLogWeightedSpaceU_add hf (memLogWeightedSpaceU_neg hg)

theorem memLogWeightedSpaceU_smul (c : 𝕜) {f : ArithmeticFunction 𝕜}
    (hf : MemLogWeightedSpaceU f) :
    MemLogWeightedSpaceU (c • f) := by
  rcases hf with ⟨C, hC⟩
  refine ⟨‖c‖ * C, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 : ‖f n‖ / logWeight n ≤ C := hC ⟨n, rfl⟩
  calc
    ‖(c • f) n‖ / logWeight n = (‖c‖ * ‖f n‖) / logWeight n := by
      have hsmul : (c • f) n = c * f n := rfl
      rw [hsmul, norm_mul]
    _ = ‖c‖ * (‖f n‖ / logWeight n) := mul_div_assoc _ _ _
    _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left h1 (norm_nonneg c)

instance : Zero (LogWeightedSpaceU 𝕜) where
  zero := ⟨0, memLogWeightedSpaceU_zero⟩

instance : Inhabited (LogWeightedSpaceU 𝕜) :=
  ⟨0⟩

instance : Add (LogWeightedSpaceU 𝕜) where
  add f g := ⟨(f : ArithmeticFunction 𝕜) + g,
    memLogWeightedSpaceU_add f.coe_memLogWeightedSpaceU g.coe_memLogWeightedSpaceU⟩

instance : Neg (LogWeightedSpaceU 𝕜) where
  neg f := ⟨-(f : ArithmeticFunction 𝕜), memLogWeightedSpaceU_neg f.coe_memLogWeightedSpaceU⟩

instance : Sub (LogWeightedSpaceU 𝕜) where
  sub f g := ⟨(f : ArithmeticFunction 𝕜) - g,
    memLogWeightedSpaceU_sub f.coe_memLogWeightedSpaceU g.coe_memLogWeightedSpaceU⟩

instance : SMul ℕ (LogWeightedSpaceU 𝕜) where
  smul k f := ⟨(k : 𝕜) • (f : ArithmeticFunction 𝕜),
    memLogWeightedSpaceU_smul (k : 𝕜) f.coe_memLogWeightedSpaceU⟩

instance : SMul ℤ (LogWeightedSpaceU 𝕜) where
  smul k f := ⟨(k : 𝕜) • (f : ArithmeticFunction 𝕜),
    memLogWeightedSpaceU_smul (k : 𝕜) f.coe_memLogWeightedSpaceU⟩

instance : SMul 𝕜 (LogWeightedSpaceU 𝕜) where
  smul c f := ⟨c • (f : ArithmeticFunction 𝕜),
    memLogWeightedSpaceU_smul c f.coe_memLogWeightedSpaceU⟩

@[simp]
theorem coe_zero : ((0 : LogWeightedSpaceU 𝕜) : ArithmeticFunction 𝕜) = 0 :=
  rfl

@[simp]
theorem coe_add (f g : LogWeightedSpaceU 𝕜) :
    ((f + g : LogWeightedSpaceU 𝕜) : ArithmeticFunction 𝕜) =
      (f : ArithmeticFunction 𝕜) + g :=
  rfl

@[simp]
theorem coe_neg (f : LogWeightedSpaceU 𝕜) :
    ((-f : LogWeightedSpaceU 𝕜) : ArithmeticFunction 𝕜) = -(f : ArithmeticFunction 𝕜) :=
  rfl

@[simp]
theorem coe_sub (f g : LogWeightedSpaceU 𝕜) :
    ((f - g : LogWeightedSpaceU 𝕜) : ArithmeticFunction 𝕜) =
      (f : ArithmeticFunction 𝕜) - g :=
  rfl

@[simp]
theorem coe_smul (c : 𝕜) (f : LogWeightedSpaceU 𝕜) :
    ((c • f : LogWeightedSpaceU 𝕜) : ArithmeticFunction 𝕜) =
      c • (f : ArithmeticFunction 𝕜) :=
  rfl

@[simp]
theorem zero_apply (n : ℕ) : (0 : LogWeightedSpaceU 𝕜) n = 0 :=
  rfl

@[simp]
theorem add_apply (f g : LogWeightedSpaceU 𝕜) (n : ℕ) : (f + g) n = f n + g n :=
  rfl

@[simp]
theorem neg_apply (f : LogWeightedSpaceU 𝕜) (n : ℕ) : (-f) n = -f n :=
  rfl

@[simp]
theorem sub_apply (f g : LogWeightedSpaceU 𝕜) (n : ℕ) : (f - g) n = f n - g n :=
  rfl

@[simp]
theorem smul_apply (c : 𝕜) (f : LogWeightedSpaceU 𝕜) (n : ℕ) : (c • f) n = c * f n :=
  rfl

/-- Proposition 3.1: `LogWeightedSpaceU 𝕜` is an additive commutative group under pointwise
operations. -/
instance : AddCommGroup (LogWeightedSpaceU 𝕜) :=
  Function.Injective.addCommGroup
    (DFunLike.coe : LogWeightedSpaceU 𝕜 → ℕ → 𝕜)
    DFunLike.coe_injective
    rfl
    (fun _ _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun f k ↦ by
      ext n
      change (k : 𝕜) * f n = k • f n
      rw [nsmul_eq_mul])
    (fun f k ↦ by
      ext n
      change (k : 𝕜) * f n = k • f n
      rw [zsmul_eq_mul])

/-- Proposition 3.1: `LogWeightedSpaceU 𝕜` is a `𝕜`-vector space (covering both `ℝ` and `ℂ`). -/
instance : Module 𝕜 (LogWeightedSpaceU 𝕜) :=
  Function.Injective.module 𝕜
    { toFun := (DFunLike.coe : LogWeightedSpaceU 𝕜 → ℕ → 𝕜)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    DFunLike.coe_injective
    (fun _ _ ↦ rfl)

end VectorSpace

/-! ### Proposition 3.2: Norm Properties -/

section NormedSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The weighted supremum norm `‖f‖ = ⨆ n, ‖f n‖ / log(2 + n)` on `LogWeightedSpaceU 𝕜`. -/
noncomputable instance : Norm (LogWeightedSpaceU 𝕜) where
  norm f := ⨆ n : ℕ, ‖f n‖ / logWeight n

theorem norm_def (f : LogWeightedSpaceU 𝕜) :
    ‖f‖ = ⨆ n : ℕ, ‖f n‖ / logWeight n :=
  rfl

theorem div_logWeight_le_norm (f : LogWeightedSpaceU 𝕜) (n : ℕ) :
    ‖f n‖ / logWeight n ≤ ‖f‖ :=
  le_ciSup (bddAbove_div_logWeight f) n

theorem norm_apply_le (f : LogWeightedSpaceU 𝕜) (n : ℕ) :
    ‖f n‖ ≤ ‖f‖ * logWeight n :=
  (div_le_iff₀ (logWeight_pos n)).mp (div_logWeight_le_norm f n)

theorem norm_le_of_forall {f : LogWeightedSpaceU 𝕜} {C : ℝ}
    (h : ∀ n, ‖f n‖ ≤ C * logWeight n) : ‖f‖ ≤ C :=
  ciSup_le fun n ↦ (div_le_iff₀ (logWeight_pos n)).mpr (h n)

theorem norm_nonneg_of_mem (f : LogWeightedSpaceU 𝕜) : 0 ≤ ‖f‖ :=
  le_trans (div_nonneg (norm_nonneg _) (logWeight_nonneg 0)) (div_logWeight_le_norm f 0)

theorem norm_eq_zero_iff (f : LogWeightedSpaceU 𝕜) : ‖f‖ = 0 ↔ f = 0 := by
  constructor
  · intro hf
    ext n
    have h1 := norm_apply_le f n
    rw [hf, zero_mul] at h1
    exact norm_le_zero_iff.mp h1
  · rintro rfl
    exact le_antisymm (norm_le_of_forall fun n ↦ by simp) (norm_nonneg_of_mem 0)

theorem norm_add_le_of_mem (f g : LogWeightedSpaceU 𝕜) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  refine norm_le_of_forall fun n ↦ ?_
  rw [add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_apply_le f n) (norm_apply_le g n))

theorem norm_neg_of_mem (f : LogWeightedSpaceU 𝕜) : ‖-f‖ = ‖f‖ := by
  simp [norm_def]

theorem norm_smul_of_mem (c : 𝕜) (f : LogWeightedSpaceU 𝕜) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  refine le_antisymm ?_ ?_
  · refine norm_le_of_forall fun n ↦ ?_
    rw [smul_apply, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_apply_le f n) (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc
      rw [zero_smul, norm_zero, zero_mul]
      exact norm_nonneg_of_mem 0
    · have hinv : ‖c⁻¹ • (c • f)‖ ≤ ‖c⁻¹‖ * ‖c • f‖ := by
        refine norm_le_of_forall fun n ↦ ?_
        rw [smul_apply, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_apply_le (c • f) n) (norm_nonneg _)
      rw [inv_smul_smul₀ hc, norm_inv] at hinv
      exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Proposition 3.2: `LogWeightedSpaceU 𝕜` is a normed additive commutative group. -/
noncomputable instance : NormedAddCommGroup (LogWeightedSpaceU 𝕜) where
  dist x y := ‖-x + y‖
  dist_self x := by simp [norm_eq_zero_iff]
  dist_comm x y := by
    have h : -x + y = -(-y + x) := by abel
    rw [h, norm_neg_of_mem]
  dist_triangle x y z := by
    have h : -x + z = (-x + y) + (-y + z) := by abel
    rw [h]
    exact norm_add_le_of_mem (-x + y) (-y + z)
  eq_of_dist_eq_zero h := neg_add_eq_zero.mp ((norm_eq_zero_iff _).mp h)

/-- Proposition 3.2: `LogWeightedSpaceU 𝕜` is a normed `𝕜`-vector space. -/
noncomputable instance : NormedSpace 𝕜 (LogWeightedSpaceU 𝕜) where
  norm_smul_le c f := (norm_smul_of_mem c f).le

end NormedSpace

/-! ### Proposition 3.3: Completeness (Banach Space) -/

section Completeness

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem cauchySeq_coord {u : ℕ → LogWeightedSpaceU 𝕜} (hu : CauchySeq u) (n : ℕ) :
    CauchySeq (fun k ↦ u k n) := by
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε
  have hw : 0 < logWeight n := logWeight_pos n
  rcases hu (ε / logWeight n) (div_pos hε hw) with ⟨N, hN⟩
  refine ⟨N, fun k hk m hm ↦ ?_⟩
  have hdist : ‖u k - u m‖ < ε / logWeight n := by
    simpa [dist_eq_norm] using hN k hk m hm
  calc
    dist (u k n) (u m n) = ‖(u k - u m) n‖ := by rw [dist_eq_norm, sub_apply]
    _ ≤ ‖u k - u m‖ * logWeight n := norm_apply_le (u k - u m) n
    _ < (ε / logWeight n) * logWeight n := mul_lt_mul_of_pos_right hdist hw
    _ = ε := div_mul_cancel₀ ε hw.ne'

private theorem tendsto_norm_sub_le_mul {u : ℕ → LogWeightedSpaceU 𝕜} {g : ℕ → 𝕜}
    (hg : ∀ n, Filter.Tendsto (fun k ↦ u k n) Filter.atTop (nhds (g n)))
    {k : ℕ} {ε : ℝ} (hk : ∀ m ≥ k, ‖u k - u m‖ ≤ ε) (n : ℕ) :
    ‖u k n - g n‖ ≤ ε * logWeight n := by
  have htend : Filter.Tendsto (fun m ↦ ‖u k n - u m n‖) Filter.atTop (nhds ‖u k n - g n‖) :=
    ((continuous_const.sub continuous_id).norm).continuousAt.tendsto.comp (hg n)
  refine le_of_tendsto htend ?_
  rw [Filter.eventually_atTop]
  refine ⟨k, fun m hm ↦ ?_⟩
  calc
    ‖u k n - u m n‖ = ‖(u k - u m) n‖ := by rw [sub_apply]
    _ ≤ ‖u k - u m‖ * logWeight n := norm_apply_le (u k - u m) n
    _ ≤ ε * logWeight n := mul_le_mul_of_nonneg_right (hk m hm) (logWeight_nonneg n)

/-- Proposition 3.3: `LogWeightedSpaceU 𝕜` is complete, hence a Banach space over `𝕜`. -/
noncomputable instance : CompleteSpace (LogWeightedSpaceU 𝕜) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord : ∀ n : ℕ, ∃ a : 𝕜, Filter.Tendsto (fun k ↦ u k n) Filter.atTop (nhds a) :=
    fun n ↦ cauchySeq_tendsto_of_complete (cauchySeq_coord hu n)
  let g : ℕ → 𝕜 := fun n ↦ Classical.choose (hcoord n)
  have hg : ∀ n, Filter.Tendsto (fun k ↦ u k n) Filter.atTop (nhds (g n)) :=
    fun n ↦ Classical.choose_spec (hcoord n)
  have hg0 : g 0 = 0 := by
    have h0 : (fun k ↦ u k 0) = fun _ ↦ (0 : 𝕜) := funext fun k ↦ map_zero (u k)
    have ht0 : Filter.Tendsto (fun k ↦ u k 0) Filter.atTop (nhds 0) := by
      rw [h0]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hg 0) ht0
  let fArith : ArithmeticFunction 𝕜 := ⟨g, hg0⟩
  have hfMem : MemLogWeightedSpaceU fArith := by
    rcases Metric.cauchySeq_iff.mp hu 1 zero_lt_one with ⟨N₀, hN₀⟩
    have hN₀' : ∀ m ≥ N₀, ‖u N₀ - u m‖ ≤ 1 := fun m hm ↦ by
      have hd : dist (u N₀) (u m) < 1 := hN₀ N₀ le_rfl m hm
      rw [dist_eq_norm] at hd
      exact hd.le
    refine ⟨‖u N₀‖ + 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hbound : ‖fArith n‖ ≤ (‖u N₀‖ + 1) * logWeight n := by
      have hdiff : ‖u N₀ n - g n‖ ≤ 1 * logWeight n :=
        tendsto_norm_sub_le_mul hg hN₀' n
      have htri : ‖g n‖ ≤ ‖u N₀ n‖ + ‖u N₀ n - g n‖ := by
        have heq : g n = u N₀ n - (u N₀ n - g n) := by ring
        calc
          ‖g n‖ = ‖u N₀ n - (u N₀ n - g n)‖ := by conv_lhs => rw [heq]
          _ ≤ ‖u N₀ n‖ + ‖u N₀ n - g n‖ := norm_sub_le _ _
      calc
        ‖fArith n‖ = ‖g n‖ := rfl
        _ ≤ ‖u N₀ n‖ + ‖u N₀ n - g n‖ := htri
        _ ≤ ‖u N₀‖ * logWeight n + 1 * logWeight n := add_le_add (norm_apply_le (u N₀) n) hdiff
        _ = (‖u N₀‖ + 1) * logWeight n := by ring
    exact (div_le_iff₀ (logWeight_pos n)).mpr hbound
  let f : LogWeightedSpaceU 𝕜 := LogWeightedSpaceU.ofMem fArith hfMem
  refine ⟨f, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk' : ∀ m ≥ k, ‖u k - u m‖ ≤ ε / 2 := fun m hm ↦ by
    have hd : dist (u k) (u m) < ε / 2 := hN k hk m (le_trans hk hm)
    rw [dist_eq_norm] at hd
    exact hd.le
  have hnorm : ‖u k - f‖ ≤ ε / 2 := by
    refine norm_le_of_forall fun n ↦ ?_
    rw [sub_apply]
    exact tendsto_norm_sub_le_mul hg hk' n
  rw [dist_eq_norm]
  linarith

/-- Explicit completeness theorem for the real space `LogWeightedSpaceU ℝ` (Proposition 3.3). -/
theorem isComplete_logWeightedSpaceU : CompleteSpace (LogWeightedSpaceU ℝ) :=
  inferInstance

/-- Explicit completeness theorem for the complex space `LogWeightedSpaceU ℂ`
(Proposition 3.3). -/
theorem isComplete_logWeightedSpaceU_complex : CompleteSpace (LogWeightedSpaceU ℂ) :=
  inferInstance

end Completeness

/-! ### Proposition 3.4: Finitely Supported Subspace and Truncation Approximation -/

section FinitelySupported

/-- The submodule `U₀` of finitely supported functions in `LogWeightedSpaceU 𝕜` (those vanishing
for all sufficiently large `n`). -/
@[expose] def finitelySupportedSubmodule (𝕜 : Type*) [RCLike 𝕜] :
    Submodule 𝕜 (LogWeightedSpaceU 𝕜) where
  carrier := { f : LogWeightedSpaceU 𝕜 | ∃ N : ℕ, ∀ n, N < n → f n = 0 }
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [add_apply, h₁ n (lt_of_le_of_lt (le_max_left _ _) hn),
      h₂ n (lt_of_le_of_lt (le_max_right _ _) hn), add_zero]
  smul_mem' := by
    rintro c f ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [smul_apply, hN n hn, mul_zero]

@[simp]
theorem mem_finitelySupportedSubmodule {𝕜 : Type*} [RCLike 𝕜] {f : LogWeightedSpaceU 𝕜} :
    f ∈ finitelySupportedSubmodule 𝕜 ↔ ∃ N : ℕ, ∀ n, N < n → f n = 0 :=
  Iff.rfl

/-- Coordinate truncation of an arithmetic function at index `N`. -/
@[expose] def truncateArith (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (f : LogWeightedSpaceU 𝕜) :
    ArithmeticFunction 𝕜 where
  toFun n := if n ≤ N then f n else 0
  map_zero' := by simp

theorem memLogWeightedSpaceU_truncateArith {𝕜 : Type*} [RCLike 𝕜] (N : ℕ)
    (f : LogWeightedSpaceU 𝕜) :
    MemLogWeightedSpaceU (truncateArith 𝕜 N f) := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp only [truncateArith, ArithmeticFunction.coe_mk]
  split_ifs
  · exact div_logWeight_le_norm f n
  · simp [norm_nonneg f]

/-- Truncation operator `P_N : LogWeightedSpaceU 𝕜 → LogWeightedSpaceU 𝕜` retaining coordinates
`n ≤ N` and setting `n > N` to `0`. -/
@[expose] noncomputable def truncate (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (f : LogWeightedSpaceU 𝕜) :
    LogWeightedSpaceU 𝕜 :=
  LogWeightedSpaceU.ofMem (truncateArith 𝕜 N f) (memLogWeightedSpaceU_truncateArith N f)

@[simp]
theorem truncate_apply {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (f : LogWeightedSpaceU 𝕜) (n : ℕ) :
    truncate 𝕜 N f n = if n ≤ N then f n else 0 :=
  rfl

theorem truncate_apply_of_le {𝕜 : Type*} [RCLike 𝕜] {N n : ℕ} (h : n ≤ N)
    (f : LogWeightedSpaceU 𝕜) :
    truncate 𝕜 N f n = f n :=
  ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

theorem truncate_apply_of_gt {𝕜 : Type*} [RCLike 𝕜] {N n : ℕ} (h : N < n)
    (f : LogWeightedSpaceU 𝕜) :
    truncate 𝕜 N f n = 0 :=
  ite_eq_right_iff.mpr fun hn ↦ False.elim ((not_le.mpr h) hn)

theorem truncate_mem_finitelySupported {𝕜 : Type*} [RCLike 𝕜] (N : ℕ)
    (f : LogWeightedSpaceU 𝕜) :
    truncate 𝕜 N f ∈ finitelySupportedSubmodule 𝕜 :=
  ⟨N, fun _ hn ↦ truncate_apply_of_gt hn f⟩

theorem norm_sub_truncate_le {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (f : LogWeightedSpaceU 𝕜) :
    ‖f - truncate 𝕜 N f‖ ≤ ‖f‖ := by
  refine norm_le_of_forall fun n ↦ ?_
  rw [sub_apply, truncate_apply]
  split_ifs
  · simp [mul_nonneg (norm_nonneg f) (logWeight_nonneg n)]
  · simpa using norm_apply_le f n

/-- Proposition 3.4 (repaired): for every `f ∈ LogWeightedSpaceU 𝕜` satisfying the weighted decay
`‖f n‖ / logWeight n → 0`, the truncations `truncate 𝕜 N f` converge to `f` in norm as `N → ∞`. -/
theorem tendsto_truncate {𝕜 : Type*} [RCLike 𝕜] {f : LogWeightedSpaceU 𝕜}
    (hf : Filter.Tendsto (fun n ↦ ‖f n‖ / logWeight n) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N ↦ truncate 𝕜 N f) Filter.atTop (nhds f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp hf (ε / 2) (half_pos hε) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hnorm : ‖f - truncate 𝕜 N f‖ ≤ ε / 2 := by
    refine norm_le_of_forall fun n ↦ ?_
    rw [sub_apply, truncate_apply]
    split_ifs with hn
    · simp [mul_nonneg (half_pos hε).le (logWeight_nonneg n)]
    · have hn0 : N₀ ≤ n := le_trans hN (le_of_not_ge hn)
      have hdist : dist (‖f n‖ / logWeight n) 0 < ε / 2 := hN₀ n hn0
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (norm_nonneg _) (logWeight_nonneg n))] at hdist
      simpa using (div_le_iff₀ (logWeight_pos n)).mp hdist.le
  rw [dist_eq_norm, norm_sub_rev]
  linarith

/-- Proposition 3.4 (repaired): any `f ∈ LogWeightedSpaceU 𝕜` with `‖f n‖ / logWeight n → 0`
can be arbitrarily closely approximated by elements of `finitelySupportedSubmodule 𝕜`. -/
theorem exists_finitelySupported_norm_sub_lt {𝕜 : Type*} [RCLike 𝕜] {f : LogWeightedSpaceU 𝕜}
    (hf : Filter.Tendsto (fun n ↦ ‖f n‖ / logWeight n) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ finitelySupportedSubmodule 𝕜, ‖f - g‖ < ε := by
  rcases Metric.tendsto_atTop.mp (tendsto_truncate hf) ε hε with ⟨N, hN⟩
  refine ⟨truncate 𝕜 N f, truncate_mem_finitelySupported N f, ?_⟩
  have hd : dist (truncate 𝕜 N f) f < ε := hN N le_rfl
  rwa [dist_eq_norm, norm_sub_rev] at hd

/-- Exact characterization of the closure of `finitelySupportedSubmodule 𝕜` in
`LogWeightedSpaceU 𝕜` as the closed subspace of functions satisfying `‖f n‖ / logWeight n → 0`. -/
theorem mem_closure_finitelySupportedSubmodule_iff {𝕜 : Type*} [RCLike 𝕜]
    (f : LogWeightedSpaceU 𝕜) :
    f ∈ closure (finitelySupportedSubmodule 𝕜 : Set (LogWeightedSpaceU 𝕜)) ↔
      Filter.Tendsto (fun n ↦ ‖f n‖ / logWeight n) Filter.atTop (nhds 0) := by
  constructor
  · intro hcl
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.mem_closure_iff.mp hcl ε hε with ⟨g, hg, hfg⟩
    rcases hg with ⟨N, hN⟩
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    have hgn : g n = 0 := hN n (Nat.lt_of_succ_le hn)
    rw [dist_eq_norm] at hfg
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (logWeight_nonneg n))]
    calc
      ‖f n‖ / logWeight n = ‖(f - g) n‖ / logWeight n := by simp [hgn]
      _ ≤ ‖f - g‖ := div_logWeight_le_norm (f - g) n
      _ < ε := hfg
  · intro hf
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases exists_finitelySupported_norm_sub_lt hf hε with ⟨g, hg, hfg⟩
    refine ⟨g, hg, ?_⟩
    rwa [dist_eq_norm]

/-- Counterexample to the un-repaired universal density claim in Proposition 3.4: the function
`n ↦ log(2 + n)` (`n ≥ 1`) belongs to `LogWeightedSpaceU 𝕜` and lies at distance `≥ 1` from every
finitely supported element. -/
@[expose] noncomputable def logWeightArith (𝕜 : Type*) [RCLike 𝕜] : ArithmeticFunction 𝕜 where
  toFun n := if n = 0 then 0 else algebraMap ℝ 𝕜 (logWeight n)
  map_zero' := by simp

theorem memLogWeightedSpaceU_logWeightArith (𝕜 : Type*) [RCLike 𝕜] :
    MemLogWeightedSpaceU (logWeightArith 𝕜) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp only [logWeightArith, ArithmeticFunction.coe_mk]
  split_ifs with hn
  · simp
  · rw [RCLike.norm_ofReal, abs_of_nonneg (logWeight_nonneg n), div_self (logWeight_ne_zero n)]

/-- The canonical boundary element `n ↦ log(2 + n)` (`n ≥ 1`) in `LogWeightedSpaceU 𝕜`. -/
@[expose] noncomputable def logWeightElement (𝕜 : Type*) [RCLike 𝕜] : LogWeightedSpaceU 𝕜 :=
  LogWeightedSpaceU.ofMem (logWeightArith 𝕜) (memLogWeightedSpaceU_logWeightArith 𝕜)

@[simp]
theorem logWeightElement_apply (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    logWeightElement 𝕜 n = if n = 0 then 0 else algebraMap ℝ 𝕜 (logWeight n) :=
  rfl

theorem one_le_norm_sub_of_finitelySupported (𝕜 : Type*) [RCLike 𝕜]
    {g : LogWeightedSpaceU 𝕜} (hg : g ∈ finitelySupportedSubmodule 𝕜) :
    1 ≤ ‖logWeightElement 𝕜 - g‖ := by
  rcases hg with ⟨N, hN⟩
  have hgn : g (N + 1) = 0 := hN (N + 1) (Nat.lt_succ_self N)
  have hne : N + 1 ≠ 0 := Nat.succ_ne_zero N
  have hval : ‖(logWeightElement 𝕜 - g) (N + 1)‖ = logWeight (N + 1) := by
    rw [sub_apply, logWeightElement_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)),
      hgn, sub_zero, RCLike.norm_ofReal, abs_of_nonneg (logWeight_nonneg (N + 1))]
  calc
    1 = logWeight (N + 1) / logWeight (N + 1) := (div_self (logWeight_ne_zero (N + 1))).symm
    _ = ‖(logWeightElement 𝕜 - g) (N + 1)‖ / logWeight (N + 1) := by rw [hval]
    _ ≤ ‖logWeightElement 𝕜 - g‖ := div_logWeight_le_norm (logWeightElement 𝕜 - g) (N + 1)

/-- Disproof of the un-repaired universal density statement in Proposition 3.4:
`finitelySupportedSubmodule 𝕜` is not dense in `LogWeightedSpaceU 𝕜`. -/
theorem not_denseRange_finitelySupported (𝕜 : Type*) [RCLike 𝕜] :
    ¬ DenseRange ((↑) : finitelySupportedSubmodule 𝕜 → LogWeightedSpaceU 𝕜) := by
  intro hdense
  have hcl : logWeightElement 𝕜 ∈
      closure (Set.range ((↑) : finitelySupportedSubmodule 𝕜 → LogWeightedSpaceU 𝕜)) :=
    hdense (logWeightElement 𝕜)
  rcases Metric.mem_closure_iff.mp hcl 1 zero_lt_one with ⟨_, ⟨⟨g, hg⟩, rfl⟩, hdist⟩
  rw [dist_eq_norm] at hdist
  linarith [one_le_norm_sub_of_finitelySupported 𝕜 hg]

end FinitelySupported

end Papers.arxiv_2510_00008

end
