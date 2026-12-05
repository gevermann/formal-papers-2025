module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Cesar dos Santos Filho, "Regular
   orders on triangular fuzzy numbers and the weak law of trichotomy", arXiv:2504.21001 (v1),
   https://arxiv.org/abs/2504.21001v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.FuzzyNumber.Arithmetic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangular Fuzzy Numbers, Arithmetic, and Nullifying Sets

This module realizes the space $\mathbb{T}$ of triangular fuzzy numbers as a subtype of the
canonical `FuzzyNumber` carrier, establishes coordinate, support, and arithmetic APIs, and defines
the $0$-symmetric set $I_0$ and nullifying sets $N_{ull}(\alpha)$.

## Main declarations

- `IsTriangular`, `TriangularFuzzy`: triangular fuzzy numbers as a subtype of `FuzzyNumber`.
- `TriangularFuzzy.triangular`, `TriangularFuzzy.lo`, `TriangularFuzzy.mid`, `TriangularFuzzy.hi`,
  `TriangularFuzzy.crisp`: triple coordinates, support endpoints, and scalar embedding.
- `TriangularFuzzy.zeroSymmSet`, `TriangularFuzzy.nullifyingSet`: $I_0$ and $N_{ull}(\alpha)$.

## Source correspondence

Formalizes `def:OperacoesAritmeticas`, `eq:0SimetricosNaoNulos`, and `eq:Anuladores` (with
properties 1-4) of Section 2 (`sec:DefinicoesBasicas`) of arXiv:2504.21001v1.

## Formalization Notes

- `eq:Anuladores` property 4: `N_{ull}(\alpha + t\beta) = N_{ull}(\alpha) + t N_{ull}(\beta)`
  fails equality in general (`exists_nullifyingSet_add_ne`); only `⊇` holds
  (`add_smul_nullifyingSet_subset`).
-/

namespace Papers.arxiv_2504_21001

open PaperLib

@[expose] public section

/-- Predicate characterizing triangular fuzzy numbers inside `FuzzyNumber`. -/
def IsTriangular (X : FuzzyNumber) : Prop :=
  ∃ a₁ a a₂ : ℝ, ∃ (h₁ : a₁ ≤ a) (h₂ : a ≤ a₂), X = FuzzyNumber.triangular a₁ a a₂ h₁ h₂

/-- The space $\mathbb{T}$ of triangular fuzzy numbers, realized as the subtype of `FuzzyNumber`
consisting of triangular fuzzy numbers. -/
@[ext]
structure TriangularFuzzy where
  /-- The underlying `FuzzyNumber`. -/
  val : FuzzyNumber
  /-- Proof that `val` is a triangular fuzzy number. -/
  isTriangular : IsTriangular val

namespace TriangularFuzzy

private lemma zero_mem_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
private lemma one_mem_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

theorem val_injective : Function.Injective TriangularFuzzy.val := by
  intro ⟨x, _⟩ ⟨y, _⟩ h
  cases h
  rfl

/-- Construct a triangular fuzzy number `(a₁, a, a₂)` with `a₁ ≤ a ≤ a₂` in `FuzzyNumber`. -/
noncomputable def triangular (a₁ a a₂ : ℝ) (h₁ : a₁ ≤ a) (h₂ : a ≤ a₂) : TriangularFuzzy :=
  ⟨FuzzyNumber.triangular a₁ a a₂ h₁ h₂, ⟨a₁, a, a₂, h₁, h₂, rfl⟩⟩

@[simp]
lemma val_triangular (a₁ a a₂ : ℝ) (h₁ : a₁ ≤ a) (h₂ : a ≤ a₂) :
    (triangular a₁ a a₂ h₁ h₂).val = FuzzyNumber.triangular a₁ a a₂ h₁ h₂ := rfl

/-- Left support endpoint $a_1 = X^-(0)$ of a triangular fuzzy number. -/
noncomputable def lo (α : TriangularFuzzy) : ℝ := α.val.lower 0

/-- Mode / probable value $a = X^-(1)$ of a triangular fuzzy number. -/
noncomputable def mid (α : TriangularFuzzy) : ℝ := α.val.lower 1

/-- Right support endpoint $a_2 = X^+(0)$ of a triangular fuzzy number. -/
noncomputable def hi (α : TriangularFuzzy) : ℝ := α.val.upper 0

lemma lo_def (α : TriangularFuzzy) : α.lo = α.val.lower 0 := rfl
lemma mid_def (α : TriangularFuzzy) : α.mid = α.val.lower 1 := rfl
lemma hi_def (α : TriangularFuzzy) : α.hi = α.val.upper 0 := rfl

@[simp]
lemma lo_triangular (a₁ a a₂ : ℝ) (h₁ : a₁ ≤ a) (h₂ : a ≤ a₂) :
    (triangular a₁ a a₂ h₁ h₂).lo = a₁ := by
  simp [lo_def, triangular, FuzzyNumber.lower_triangular]

@[simp]
lemma mid_triangular (a₁ a a₂ : ℝ) (h₁ : a₁ ≤ a) (h₂ : a ≤ a₂) :
    (triangular a₁ a a₂ h₁ h₂).mid = a := by
  simp [mid_def, triangular, FuzzyNumber.lower_triangular]

@[simp]
lemma hi_triangular (a₁ a a₂ : ℝ) (h₁ : a₁ ≤ a) (h₂ : a ≤ a₂) :
    (triangular a₁ a a₂ h₁ h₂).hi = a₂ := by
  simp [hi_def, triangular, FuzzyNumber.upper_triangular]

/-- Ordering `α.lo ≤ α.mid` for every `α : TriangularFuzzy`. -/
theorem lo_le_mid (α : TriangularFuzzy) : α.lo ≤ α.mid := by
  rcases α with ⟨X, a₁, a, a₂, h₁, h₂, rfl⟩
  simpa [lo_def, mid_def, FuzzyNumber.lower_triangular] using h₁

/-- Ordering `α.mid ≤ α.hi` for every `α : TriangularFuzzy`. -/
theorem mid_le_hi (α : TriangularFuzzy) : α.mid ≤ α.hi := by
  rcases α with ⟨X, a₁, a, a₂, h₁, h₂, rfl⟩
  simpa [mid_def, hi_def, FuzzyNumber.lower_triangular, FuzzyNumber.upper_triangular] using h₂

/-- Ordering `α.lo ≤ α.hi` for every `α : TriangularFuzzy`. -/
theorem lo_le_hi (α : TriangularFuzzy) : α.lo ≤ α.hi :=
  α.lo_le_mid.trans α.mid_le_hi

/-- Canonical representation of any `α : TriangularFuzzy` as `triangular α.lo α.mid α.hi`. -/
@[simp]
theorem triangular_lo_mid_hi (α : TriangularFuzzy) :
    triangular α.lo α.mid α.hi α.lo_le_mid α.mid_le_hi = α := by
  rcases α with ⟨X, a₁, a, a₂, h₁, h₂, rfl⟩
  let α' : TriangularFuzzy := ⟨FuzzyNumber.triangular a₁ a a₂ h₁ h₂, ⟨a₁, a, a₂, h₁, h₂, rfl⟩⟩
  have hlo : α'.lo = a₁ := lo_triangular a₁ a a₂ h₁ h₂
  have hmid : α'.mid = a := mid_triangular a₁ a a₂ h₁ h₂
  have hhi : α'.hi = a₂ := hi_triangular a₁ a a₂ h₁ h₂
  apply TriangularFuzzy.ext
  refine FuzzyNumber.ext_bounds fun t ht ↦ ?_
  change (FuzzyNumber.triangular α'.lo α'.mid α'.hi _ _).lower t =
      (FuzzyNumber.triangular a₁ a a₂ h₁ h₂).lower t ∧
    (FuzzyNumber.triangular α'.lo α'.mid α'.hi _ _).upper t =
      (FuzzyNumber.triangular a₁ a a₂ h₁ h₂).upper t
  simp only [FuzzyNumber.lower_triangular, FuzzyNumber.upper_triangular, ht, hlo, hmid, hhi,
    and_self]

/-- Extensionality by triple coordinates `(lo, mid, hi)`. -/
theorem ext_coords {α β : TriangularFuzzy} (h₁ : α.lo = β.lo) (h₂ : α.mid = β.mid)
    (h₃ : α.hi = β.hi) : α = β := by
  rw [← triangular_lo_mid_hi α, ← triangular_lo_mid_hi β]
  apply TriangularFuzzy.ext
  change FuzzyNumber.triangular α.lo α.mid α.hi _ _ =
    FuzzyNumber.triangular β.lo β.mid β.hi _ _
  refine FuzzyNumber.ext_bounds fun t ht ↦ ?_
  simp only [FuzzyNumber.lower_triangular, FuzzyNumber.upper_triangular, ht, h₁, h₂, h₃, and_self]

/-- Equivalence `α = β ↔ α.lo = β.lo ∧ α.mid = β.mid ∧ α.hi = β.hi`. -/
theorem ext_coords_iff {α β : TriangularFuzzy} :
    α = β ↔ α.lo = β.lo ∧ α.mid = β.mid ∧ α.hi = β.hi :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ext_coords h₁ h₂ h₃⟩

private lemma fuzzySupport_nonempty (X : FuzzyNumber) :
    (FuzzySet.fuzzySupport X Set.univ).Nonempty := by
  obtain ⟨t₀, ht₀⟩ := X.exists_eq_one
  exact ⟨t₀, FuzzySet.mem_fuzzySupport.mpr ⟨Set.mem_univ _, by linarith⟩⟩

private lemma fuzzySupport_bddBelow (X : FuzzyNumber) :
    BddBelow (FuzzySet.fuzzySupport X Set.univ) :=
  ⟨X.lower 0, fun _ ht ↦
    ((X.mem_levelSet_iff zero_le_one).mp
      (X.levelSet_zero ▸ subset_closure ht)).1⟩

private lemma fuzzySupport_bddAbove (X : FuzzyNumber) :
    BddAbove (FuzzySet.fuzzySupport X Set.univ) :=
  ⟨X.upper 0, fun _ ht ↦
    ((X.mem_levelSet_iff zero_le_one).mp
      (X.levelSet_zero ▸ subset_closure ht)).2⟩

/-- Identification of `α.lo` with `sInf (FuzzySet.fuzzySupport α.val Set.univ)`. -/
theorem lo_eq_sInf_fuzzySupport (α : TriangularFuzzy) :
    α.lo = sInf (FuzzySet.fuzzySupport α.val Set.univ) := by
  rw [lo_def]
  have hne := fuzzySupport_nonempty α.val
  have hbb := fuzzySupport_bddBelow α.val
  have hba := fuzzySupport_bddAbove α.val
  refine le_antisymm (le_csInf hne fun t ht ↦ ?_) ?_
  · exact ((α.val.mem_levelSet_iff zero_le_one).mp (α.val.levelSet_zero ▸ subset_closure ht)).1
  · have hsub : α.val.levelSet 0 ⊆
        Set.Icc (sInf (FuzzySet.fuzzySupport α.val Set.univ))
          (sSup (FuzzySet.fuzzySupport α.val Set.univ)) := by
      rw [α.val.levelSet_zero]
      exact isClosed_Icc.closure_subset_iff.mpr fun t ht ↦ ⟨csInf_le hbb ht, le_csSup hba ht⟩
    exact (hsub ((α.val.mem_levelSet_iff zero_le_one).mpr
      ⟨le_rfl, α.val.lower_le_upper zero_le_one⟩)).1

/-- Identification of `α.hi` with `sSup (FuzzySet.fuzzySupport α.val Set.univ)`. -/
theorem hi_eq_sSup_fuzzySupport (α : TriangularFuzzy) :
    α.hi = sSup (FuzzySet.fuzzySupport α.val Set.univ) := by
  rw [hi_def]
  have hne := fuzzySupport_nonempty α.val
  have hbb := fuzzySupport_bddBelow α.val
  have hba := fuzzySupport_bddAbove α.val
  refine le_antisymm ?_ (csSup_le hne fun t ht ↦ ?_)
  · have hsub : α.val.levelSet 0 ⊆
        Set.Icc (sInf (FuzzySet.fuzzySupport α.val Set.univ))
          (sSup (FuzzySet.fuzzySupport α.val Set.univ)) := by
      rw [α.val.levelSet_zero]
      exact isClosed_Icc.closure_subset_iff.mpr fun t ht ↦ ⟨csInf_le hbb ht, le_csSup hba ht⟩
    exact (hsub ((α.val.mem_levelSet_iff zero_le_one).mpr
      ⟨α.val.lower_le_upper zero_le_one, le_rfl⟩)).2
  · exact ((α.val.mem_levelSet_iff zero_le_one).mp (α.val.levelSet_zero ▸ subset_closure ht)).2

/-- Scalar embedding $\mathbb{R} \hookrightarrow \mathbb{T}$ sending $t$ to `crisp t`. -/
noncomputable def crisp (t : ℝ) : TriangularFuzzy :=
  ⟨FuzzyNumber.crisp t, ⟨t, t, t, le_rfl, le_rfl, FuzzyNumber.ext_bounds fun s hs ↦ by
    simp [FuzzyNumber.lower_crisp, FuzzyNumber.upper_crisp, FuzzyNumber.lower_triangular,
      FuzzyNumber.upper_triangular, hs]⟩⟩

@[simp]
lemma val_crisp (t : ℝ) : (crisp t).val = FuzzyNumber.crisp t := rfl

@[simp]
lemma lo_crisp (t : ℝ) : (crisp t).lo = t := by
  simp [lo_def, FuzzyNumber.lower_crisp]

@[simp]
lemma mid_crisp (t : ℝ) : (crisp t).mid = t := by
  simp [mid_def, FuzzyNumber.lower_crisp]

@[simp]
lemma hi_crisp (t : ℝ) : (crisp t).hi = t := by
  simp [hi_def, FuzzyNumber.upper_crisp]

theorem crisp_eq_triangular (t : ℝ) : crisp t = triangular t t t le_rfl le_rfl :=
  ext_coords (by simp) (by simp) (by simp)

theorem crisp_injective : Function.Injective crisp := fun _ _ h ↦ by
  simpa using congrArg lo h

@[simp]
theorem crisp_inj {r s : ℝ} : crisp r = crisp s ↔ r = s :=
  crisp_injective.eq_iff

noncomputable instance instZero : Zero TriangularFuzzy where
  zero := crisp 0

@[simp]
lemma val_zero : (0 : TriangularFuzzy).val = 0 := rfl

@[simp]
lemma crisp_zero : crisp 0 = 0 := rfl

@[simp]
lemma lo_zero : (0 : TriangularFuzzy).lo = 0 := lo_crisp 0

@[simp]
lemma mid_zero : (0 : TriangularFuzzy).mid = 0 := mid_crisp 0

@[simp]
lemma hi_zero : (0 : TriangularFuzzy).hi = 0 := hi_crisp 0

theorem isTriangular_add {X Y : FuzzyNumber} (hX : IsTriangular X) (hY : IsTriangular Y) :
    IsTriangular (X + Y) := by
  rcases hX with ⟨a₁, a, a₂, ha₁, ha₂, rfl⟩
  rcases hY with ⟨b₁, b, b₂, hb₁, hb₂, rfl⟩
  exact ⟨a₁ + b₁, a + b, a₂ + b₂, add_le_add ha₁ hb₁, add_le_add ha₂ hb₂,
    FuzzyNumber.triangular_add a₁ a a₂ b₁ b b₂ ha₁ ha₂ hb₁ hb₂⟩

noncomputable instance instAdd : Add TriangularFuzzy where
  add α β := ⟨α.val + β.val, isTriangular_add α.isTriangular β.isTriangular⟩

@[simp]
lemma val_add (α β : TriangularFuzzy) : (α + β).val = α.val + β.val := rfl

@[simp]
lemma lo_add (α β : TriangularFuzzy) : (α + β).lo = α.lo + β.lo := by
  simp [lo_def, FuzzyNumber.lower_add]

@[simp]
lemma mid_add (α β : TriangularFuzzy) : (α + β).mid = α.mid + β.mid := by
  simp [mid_def, FuzzyNumber.lower_add]

@[simp]
lemma hi_add (α β : TriangularFuzzy) : (α + β).hi = α.hi + β.hi := by
  simp [hi_def, FuzzyNumber.upper_add]

theorem triangular_add (a₁ a a₂ b₁ b b₂ : ℝ) (h₁ : a₁ ≤ a) (h₂ : a ≤ a₂)
    (h₃ : b₁ ≤ b) (h₄ : b ≤ b₂) :
    triangular a₁ a a₂ h₁ h₂ + triangular b₁ b b₂ h₃ h₄ =
      triangular (a₁ + b₁) (a + b) (a₂ + b₂) (add_le_add h₁ h₃) (add_le_add h₂ h₄) :=
  ext_coords (by simp) (by simp) (by simp)

theorem isTriangular_smul (t : ℝ) {X : FuzzyNumber} (hX : IsTriangular X) :
    IsTriangular (t • X) := by
  rcases hX with ⟨a₁, a, a₂, h₁, h₂, rfl⟩
  rcases le_total 0 t with ht | ht
  · exact ⟨t * a₁, t * a, t * a₂, mul_le_mul_of_nonneg_left h₁ ht,
      mul_le_mul_of_nonneg_left h₂ ht, FuzzyNumber.triangular_smul_of_nonneg ht a₁ a a₂ h₁ h₂⟩
  · exact ⟨t * a₂, t * a, t * a₁, mul_le_mul_of_nonpos_left h₂ ht,
      mul_le_mul_of_nonpos_left h₁ ht, FuzzyNumber.triangular_smul_of_nonpos ht a₁ a a₂ h₁ h₂⟩

noncomputable instance instSMul : SMul ℝ TriangularFuzzy where
  smul t α := ⟨t • α.val, isTriangular_smul t α.isTriangular⟩

@[simp]
lemma val_smul (t : ℝ) (α : TriangularFuzzy) : (t • α).val = t • α.val := rfl

lemma lo_smul_of_nonneg {t : ℝ} (ht : 0 ≤ t) (α : TriangularFuzzy) :
    (t • α).lo = t * α.lo := by
  simp [lo_def, FuzzyNumber.lower_smul_of_nonneg ht]

lemma hi_smul_of_nonneg {t : ℝ} (ht : 0 ≤ t) (α : TriangularFuzzy) :
    (t • α).hi = t * α.hi := by
  simp [hi_def, FuzzyNumber.upper_smul_of_nonneg ht]

lemma lo_smul_of_nonpos {t : ℝ} (ht : t ≤ 0) (α : TriangularFuzzy) :
    (t • α).lo = t * α.hi := by
  simp [lo_def, hi_def, FuzzyNumber.lower_smul_of_nonpos ht α.val zero_mem_Icc]

lemma hi_smul_of_nonpos {t : ℝ} (ht : t ≤ 0) (α : TriangularFuzzy) :
    (t • α).hi = t * α.lo := by
  simp [hi_def, lo_def, FuzzyNumber.upper_smul_of_nonpos ht α.val zero_mem_Icc]

@[simp]
lemma mid_smul (t : ℝ) (α : TriangularFuzzy) : (t • α).mid = t * α.mid := by
  rcases le_total 0 t with ht | ht
  · simp [mid_def, FuzzyNumber.lower_smul_of_nonneg ht]
  · have hm : α.val.upper 1 = α.val.lower 1 := by
      rcases α with ⟨X, a₁, a, a₂, h₁, h₂, rfl⟩
      simp [FuzzyNumber.lower_triangular, FuzzyNumber.upper_triangular]
    simp [mid_def, FuzzyNumber.lower_smul_of_nonpos ht α.val one_mem_Icc, hm]

theorem isTriangular_neg {X : FuzzyNumber} (hX : IsTriangular X) :
    IsTriangular (-X) := by
  rcases hX with ⟨a₁, a, a₂, h₁, h₂, rfl⟩
  exact ⟨-a₂, -a, -a₁, neg_le_neg h₂, neg_le_neg h₁, FuzzyNumber.triangular_neg a₁ a a₂ h₁ h₂⟩

noncomputable instance instNeg : Neg TriangularFuzzy where
  neg α := ⟨-α.val, isTriangular_neg α.isTriangular⟩

@[simp]
lemma val_neg (α : TriangularFuzzy) : (-α).val = -α.val := rfl

lemma neg_eq_neg_one_smul (α : TriangularFuzzy) : -α = (-1 : ℝ) • α := rfl

@[simp]
lemma lo_neg (α : TriangularFuzzy) : (-α).lo = -α.hi := by
  simp [lo_def, hi_def, FuzzyNumber.lower_neg]

@[simp]
lemma mid_neg (α : TriangularFuzzy) : (-α).mid = -α.mid := by
  rw [neg_eq_neg_one_smul, mid_smul, neg_one_mul]

@[simp]
lemma hi_neg (α : TriangularFuzzy) : (-α).hi = -α.lo := by
  simp [lo_def, hi_def, FuzzyNumber.upper_neg]

@[simp]
theorem neg_neg_tfn (α : TriangularFuzzy) : -(-α) = α :=
  ext_coords (by simp) (by simp) (by simp)

@[simp]
theorem neg_zero_tfn : -(0 : TriangularFuzzy) = 0 :=
  ext_coords (by simp) (by simp) (by simp)

theorem isTriangular_sub {X Y : FuzzyNumber} (hX : IsTriangular X) (hY : IsTriangular Y) :
    IsTriangular (X - Y) := by
  rw [FuzzyNumber.sub_eq_add_neg]
  exact isTriangular_add hX (isTriangular_neg hY)

noncomputable instance instSub : Sub TriangularFuzzy where
  sub α β := ⟨α.val - β.val, isTriangular_sub α.isTriangular β.isTriangular⟩

@[simp]
lemma val_sub (α β : TriangularFuzzy) : (α - β).val = α.val - β.val := rfl

lemma sub_eq_add_neg (α β : TriangularFuzzy) : α - β = α + (-β) :=
  TriangularFuzzy.ext (FuzzyNumber.sub_eq_add_neg α.val β.val)

@[simp]
lemma lo_sub (α β : TriangularFuzzy) : (α - β).lo = α.lo - β.hi := by
  simp [lo_def, hi_def, FuzzyNumber.lower_sub]

@[simp]
lemma mid_sub (α β : TriangularFuzzy) : (α - β).mid = α.mid - β.mid := by
  rw [sub_eq_add_neg, mid_add, mid_neg, _root_.sub_eq_add_neg]

@[simp]
lemma hi_sub (α β : TriangularFuzzy) : (α - β).hi = α.hi - β.lo := by
  simp [lo_def, hi_def, FuzzyNumber.upper_sub]

noncomputable instance instAddCommMonoid : AddCommMonoid TriangularFuzzy where
  add := (· + ·)
  zero := 0
  add_assoc α β γ := TriangularFuzzy.ext (add_assoc α.val β.val γ.val)
  zero_add α := TriangularFuzzy.ext (by simp)
  add_zero α := TriangularFuzzy.ext (by simp)
  nsmul := nsmulRec
  add_comm α β := TriangularFuzzy.ext (add_comm α.val β.val)

noncomputable instance instDistribMulAction : DistribMulAction ℝ TriangularFuzzy where
  one_smul α := TriangularFuzzy.ext (one_smul ℝ α.val)
  mul_smul a b α := TriangularFuzzy.ext (mul_smul a b α.val)
  smul_zero a := TriangularFuzzy.ext (by simp)
  smul_add a α β := TriangularFuzzy.ext (smul_add a α.val β.val)

instance instIsRightCancelAdd : IsRightCancelAdd TriangularFuzzy where
  add_right_cancel _ _ _ h := by
    rw [ext_coords_iff] at h ⊢
    simp only [lo_add, mid_add, hi_add] at h
    exact ⟨add_right_cancel h.1, add_right_cancel h.2.1, add_right_cancel h.2.2⟩

instance instIsLeftCancelAdd : IsLeftCancelAdd TriangularFuzzy where
  add_left_cancel _ _ _ h := by
    rw [ext_coords_iff] at h ⊢
    simp only [lo_add, mid_add, hi_add] at h
    exact ⟨add_left_cancel h.1, add_left_cancel h.2.1, add_left_cancel h.2.2⟩

theorem crisp_add (r s : ℝ) : crisp (r + s) = crisp r + crisp s :=
  TriangularFuzzy.ext (FuzzyNumber.crisp_add r s)

theorem crisp_neg (r : ℝ) : crisp (-r) = -crisp r :=
  TriangularFuzzy.ext (FuzzyNumber.crisp_neg r)

theorem crisp_sub (r s : ℝ) : crisp (r - s) = crisp r - crisp s :=
  TriangularFuzzy.ext (FuzzyNumber.crisp_sub r s)

theorem crisp_smul (c r : ℝ) : crisp (c * r) = c • crisp r :=
  TriangularFuzzy.ext (FuzzyNumber.crisp_smul c r)

theorem smul_sub (c : ℝ) (α β : TriangularFuzzy) : c • (α - β) = c • α - c • β :=
  TriangularFuzzy.ext (FuzzyNumber.smul_sub c α.val β.val)

theorem neg_add_tfn (α β : TriangularFuzzy) : -(α + β) = -α + -β :=
  ext_coords (by simp; ring) (by simp; ring) (by simp; ring)

theorem neg_sub_tfn (α β : TriangularFuzzy) : -(α - β) = β - α :=
  ext_coords (by simp) (by simp) (by simp)

theorem sub_self_eq_zero_iff (α : TriangularFuzzy) : α - α = 0 ↔ ∃ t : ℝ, α = crisp t := by
  constructor
  · intro h
    refine ⟨α.mid, ext_coords ?_ (by simp) ?_⟩
    · have hlo := congrArg lo h
      simp only [lo_sub, lo_zero] at hlo
      simp only [lo_crisp]
      linarith [α.lo_le_mid, α.mid_le_hi]
    · have hhi := congrArg hi h
      simp only [hi_sub, hi_zero] at hhi
      simp only [hi_crisp]
      linarith [α.lo_le_mid, α.mid_le_hi]
  · rintro ⟨t, rfl⟩
    rw [← crisp_sub, sub_self, crisp_zero]

/-- The set $I_0 = \{\alpha \in \mathbb{T} \setminus \{0\} \mid \alpha = -\alpha\}$ of nonzero
$0$-symmetric triangular fuzzy numbers. -/
def zeroSymmSet : Set TriangularFuzzy :=
  {α : TriangularFuzzy | α ≠ 0 ∧ α = -α}

lemma zeroSymmSet_def : zeroSymmSet = {α : TriangularFuzzy | α ≠ 0 ∧ α = -α} := rfl

@[simp]
theorem mem_zeroSymmSet_iff {α : TriangularFuzzy} :
    α ∈ zeroSymmSet ↔ α ≠ 0 ∧ α = -α := Iff.rfl

theorem mem_zeroSymmSet_coords_iff {α : TriangularFuzzy} :
    α ∈ zeroSymmSet ↔ α.lo = -α.hi ∧ α.mid = 0 ∧ 0 < α.hi := by
  rw [mem_zeroSymmSet_iff, ne_eq, ext_coords_iff, ext_coords_iff]
  simp only [lo_zero, mid_zero, hi_zero, lo_neg, mid_neg, hi_neg]
  constructor
  · rintro ⟨hne, hlo, hmid, hhi⟩
    have hm0 : α.mid = 0 := by linarith
    have hpos : 0 < α.hi := by
      rcases lt_or_eq_of_le (hm0 ▸ α.mid_le_hi) with h | h
      · exact h
      · exact absurd ⟨by linarith, hm0, h.symm⟩ hne
    exact ⟨hlo, hm0, hpos⟩
  · rintro ⟨hlo, hmid, hpos⟩
    exact ⟨fun ⟨_, _, h⟩ ↦ by linarith, hlo, by linarith, by linarith⟩

theorem smul_mem_zeroSymmSet {t : ℝ} (ht : t ≠ 0) {α : TriangularFuzzy} (hα : α ∈ zeroSymmSet) :
    t • α ∈ zeroSymmSet := by
  rw [mem_zeroSymmSet_coords_iff] at hα ⊢
  rcases lt_or_gt_of_ne ht with ht' | ht'
  · rw [lo_smul_of_nonpos ht'.le, hi_smul_of_nonpos ht'.le, mid_smul, hα.1, hα.2.1]
    exact ⟨by ring, mul_zero t, mul_pos_of_neg_of_neg ht' (by linarith [hα.2.2])⟩
  · rw [lo_smul_of_nonneg ht'.le, hi_smul_of_nonneg ht'.le, mid_smul, hα.1, hα.2.1]
    exact ⟨by ring, mul_zero t, mul_pos ht' hα.2.2⟩

theorem exists_pos_smul_eq_of_mem_zeroSymmSet {α β : TriangularFuzzy}
    (hα : α ∈ zeroSymmSet) (hβ : β ∈ zeroSymmSet) :
    ∃ r : ℝ, 0 < r ∧ r • α = β := by
  rw [mem_zeroSymmSet_coords_iff] at hα hβ
  refine ⟨β.hi / α.hi, div_pos hβ.2.2 hα.2.2, ext_coords ?_ ?_ ?_⟩
  · rw [lo_smul_of_nonneg (div_pos hβ.2.2 hα.2.2).le, hα.1, hβ.1]
    field_simp [hα.2.2.ne']
  · rw [mid_smul, hα.2.1, hβ.2.1, mul_zero]
  · rw [hi_smul_of_nonneg (div_pos hβ.2.2 hα.2.2).le]
    field_simp [hα.2.2.ne']

/-- The nullifying set $N_{ull}(\alpha) = \{\beta \in \mathbb{T} \mid
\alpha - \beta \in I_0 \cup \{0\}\}$. -/
def nullifyingSet (α : TriangularFuzzy) : Set TriangularFuzzy :=
  {β : TriangularFuzzy | α - β ∈ zeroSymmSet ∪ {0}}

lemma nullifyingSet_def (α : TriangularFuzzy) :
    nullifyingSet α = {β : TriangularFuzzy | α - β ∈ zeroSymmSet ∪ {0}} := rfl

@[simp]
theorem mem_nullifyingSet_iff {α β : TriangularFuzzy} :
    β ∈ nullifyingSet α ↔ β.mid = α.mid ∧ β.lo + β.hi = α.lo + α.hi := by
  change (α - β ∈ zeroSymmSet ∨ α - β = 0) ↔ _
  rw [mem_zeroSymmSet_coords_iff, ext_coords_iff]
  simp only [lo_sub, mid_sub, hi_sub, lo_zero, mid_zero, hi_zero]
  constructor
  · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨hm, hs⟩
    by_cases h0 : 0 < α.hi - β.lo
    · left; exact ⟨by linarith, by linarith, h0⟩
    · right
      have h1 : α.hi ≤ β.lo := by linarith [not_lt.mp h0]
      have h2 : β.lo ≤ β.mid := β.lo_le_mid
      have h3 : α.mid ≤ α.hi := α.mid_le_hi
      have h4 : β.mid ≤ β.hi := β.mid_le_hi
      have h5 : α.lo ≤ α.mid := α.lo_le_mid
      exact ⟨by linarith, by linarith, by linarith⟩

theorem self_mem_nullifyingSet (α : TriangularFuzzy) : α ∈ nullifyingSet α :=
  mem_nullifyingSet_iff.mpr ⟨rfl, rfl⟩

theorem nullifyingSet_eq_iff {α β : TriangularFuzzy} :
    nullifyingSet α = nullifyingSet β ↔ β ∈ nullifyingSet α := by
  constructor
  · intro h; rw [h]; exact self_mem_nullifyingSet β
  · intro h
    rw [mem_nullifyingSet_iff] at h
    ext γ
    simp only [mem_nullifyingSet_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem nullifyingSet_inter_nonempty_iff {α β : TriangularFuzzy} :
    (nullifyingSet α ∩ nullifyingSet β).Nonempty ↔ nullifyingSet α = nullifyingSet β := by
  constructor
  · rintro ⟨γ, hγα, hγβ⟩
    rw [mem_nullifyingSet_iff] at hγα hγβ
    exact nullifyingSet_eq_iff.mpr (mem_nullifyingSet_iff.mpr
      ⟨by linarith, by linarith⟩)
  · intro h; rw [h]; exact ⟨β, self_mem_nullifyingSet β, self_mem_nullifyingSet β⟩

theorem nullifyingSet_zero : nullifyingSet 0 = zeroSymmSet ∪ {0} := by
  ext α
  rw [mem_nullifyingSet_iff, Set.mem_union, Set.mem_singleton_iff,
    mem_zeroSymmSet_coords_iff, ext_coords_iff]
  simp only [mid_zero, lo_zero, hi_zero, add_zero]
  constructor
  · rintro ⟨hm, hs⟩
    by_cases h0 : 0 < α.hi
    · exact Or.inl ⟨by linarith, hm, h0⟩
    · right
      have h1 : α.hi ≤ 0 := not_lt.mp h0
      exact ⟨by linarith [α.lo_le_mid, α.mid_le_hi], hm, by linarith [α.mid_le_hi]⟩
  · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h2, by linarith⟩
    · exact ⟨h2, by linarith⟩

theorem add_nullifyingSet_zero (α : TriangularFuzzy) :
    (fun δ ↦ α + δ) '' nullifyingSet 0 = {β ∈ nullifyingSet α | α.hi ≤ β.hi} := by
  ext β
  simp only [Set.mem_image, nullifyingSet_zero, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, mem_nullifyingSet_iff]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    have hδ0 : δ ∈ nullifyingSet 0 := by rw [nullifyingSet_zero]; exact hδ
    rw [mem_nullifyingSet_iff, mid_zero, lo_zero, hi_zero, add_zero] at hδ0
    refine ⟨⟨by simp [hδ0.1], by simp; linarith⟩, ?_⟩
    have hδ_hi : 0 ≤ δ.hi := hδ0.1 ▸ δ.mid_le_hi
    simp [hδ_hi]
  · rintro ⟨⟨hm, hs⟩, hhi⟩
    let k := β.hi - α.hi
    have hk : 0 ≤ k := sub_nonneg.mpr hhi
    let δ := triangular (-k) 0 k (by linarith) hk
    refine ⟨δ, ?_, ext_coords ?_ ?_ ?_⟩
    · by_cases hk0 : 0 < k
      · left; rw [mem_zeroSymmSet_coords_iff]; simp [δ, hk0]
      · right; rw [ext_coords_iff]; simp [δ, le_antisymm (not_lt.mp hk0) hk]
    · simp only [lo_add, lo_triangular, δ, k]; linarith
    · simp only [mid_add, mid_triangular, add_zero, δ]; exact hm.symm
    · simp only [hi_add, hi_triangular, δ, k]; ring

theorem add_smul_nullifyingSet_subset (α β : TriangularFuzzy) (t : ℝ) :
    {γ : TriangularFuzzy | ∃ α' ∈ nullifyingSet α, ∃ β' ∈ nullifyingSet β,
      γ = α' + t • β'} ⊆ nullifyingSet (α + t • β) := by
  rintro _ ⟨α', hα', β', hβ', rfl⟩
  rw [mem_nullifyingSet_iff] at hα' hβ' ⊢
  refine ⟨?_, ?_⟩
  · simp [hα'.1, hβ'.1]
  · rcases le_total 0 t with ht | ht
    · simp only [lo_add, hi_add, lo_smul_of_nonneg ht, hi_smul_of_nonneg ht]
      nlinarith [hα'.2, hβ'.2]
    · simp only [lo_add, hi_add, lo_smul_of_nonpos ht, hi_smul_of_nonpos ht]
      nlinarith [hα'.2, hβ'.2]

/-- Source erratum witness for `eq:Anuladores` property 4: equality
`N_{ull}(\alpha + t\beta) = N_{ull}(\alpha) + t N_{ull}(\beta)` fails at
`\alpha = (0,0,2)`, `\beta = (-2,0,0)`, `t = 1`. -/
theorem exists_nullifyingSet_add_ne :
    ∃ α β : TriangularFuzzy,
      nullifyingSet (α + (1 : ℝ) • β) ≠
        {γ : TriangularFuzzy | ∃ α' ∈ nullifyingSet α, ∃ β' ∈ nullifyingSet β,
          γ = α' + (1 : ℝ) • β'} := by
  let α := triangular 0 0 2 (by norm_num) (by norm_num)
  let β := triangular (-2) 0 0 (by norm_num) (by norm_num)
  refine ⟨α, β, fun h ↦ ?_⟩
  have h0_mem : (0 : TriangularFuzzy) ∈ nullifyingSet (α + (1 : ℝ) • β) := by
    rw [mem_nullifyingSet_iff]
    simp [α, β]
  rw [h] at h0_mem
  rcases h0_mem with ⟨α', hα', β', hβ', hsum⟩
  rw [mem_nullifyingSet_iff] at hα' hβ'
  have hα_lo : α'.lo ≤ 0 := by
    have h1 := α'.lo_le_mid
    rw [hα'.1] at h1
    simpa [α] using h1
  have hα_hi : 2 ≤ α'.hi := by
    have h2 : α'.lo + α'.hi = 2 := by simpa [α] using hα'.2
    linarith
  have hβ_hi : 0 ≤ β'.hi := by
    have h1 := β'.mid_le_hi
    rw [hβ'.1] at h1
    simpa [β] using h1
  have hhi := congrArg hi hsum
  simp only [hi_zero, hi_add, hi_smul_of_nonneg zero_le_one, one_mul] at hhi
  linarith

end TriangularFuzzy

end

end Papers.arxiv_2504_21001
