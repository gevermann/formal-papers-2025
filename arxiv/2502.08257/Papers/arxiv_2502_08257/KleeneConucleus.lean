module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Carrara, Michele Pra Baldi,
   "The external version of a subclassical logic", arXiv:2502.08257,
   https://arxiv.org/abs/2502.08257v1, DOI: https://doi.org/10.1017/s1755020325100993. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.InvolutionLattice
public import Papers.arxiv_2502_08257.ConucleusRepresentation

/-!
# Four-Element Kleene Chain `K₄`, Kernel Criterion, and Kleene-Type Conuclei

Formalization of the four-element Kleene chain counterexample `K₄` (`∈ Alg(K₃)` without any
complete Boolean conucleus), the Burris–Sankappanavar kernel-intersection characterization, and
the Kleene-type conucleus criterion (`0 ∨ ½ ≠ 0`) from Section 4 of Massimiliano Carrara and
Michele Pra Baldi, *The external version of a subclassical logic* (`arXiv:2502.08257v1`).

## Main declarations

- `K4`, `k4EmbedToPiFinTwo`, `boolSkeleton_k4_subset`,
  `not_exists_completeBooleanConucleus_k4`, `k4_mem_classISP_of_skTables`,
  `k4_mem_algClass_of_skTables`, `not_admitsCompleteBooleanConucleus_k4`,
  `not_admitsExternalStructure_k4`: four-element Kleene chain `K₄`.
- `mem_classISP_iff_exists_hom_iInf_ker_eq_bot`,
  `admitsExternalStructure_iff_exists_booleanConucleus_le_or_neg`,
  `admitsExternalStructure_iff_exists_booleanConucleus_le_or_neg_of_semOr_zero_half_eq_half`:
  kernel-intersection lemma and Kleene-type conucleus criterion.

## Source correspondence

- `\label{4 element chain}`: `K4`, `k4EmbedToPiFinTwo`, `k4_mem_algClass_of_skTables`,
  `not_admitsCompleteBooleanConucleus_k4`, `not_admitsExternalStructure_k4`.
- `\label{lem: intersezione kernel}`, `\label{thm: conucleus for kleene}`:
  `mem_classISP_iff_exists_hom_iInf_ker_eq_bot`,
  `admitsExternalStructure_iff_exists_booleanConucleus_le_or_neg`,
  `admitsExternalStructure_iff_exists_booleanConucleus_le_or_neg_of_semOr_zero_half_eq_half`.
-/

public section

universe u v uV w w' w₁

namespace Papers.arxiv_2502_08257

open FirstOrder Language LogicalMatrix
open CategoryTheory (Bundled)

/-! ### 1. Example `K₄`: Four-Element Kleene Chain Without Complete Boolean Conucleus -/

section FourElementKleeneChain

/-- The four-element Kleene chain `0 < a < ¬a < 1`. -/
inductive K4 : Type
  | k0 | ka | kna | k1
  deriving DecidableEq

namespace K4

/-- Order-preserving rank of `K4` in `Fin 4`. -/
def toFin : K4 → Fin 4
  | .k0 => 0 | .ka => 1 | .kna => 2 | .k1 => 3

theorem toFin_def (x : K4) :
    x.toFin = match x with | .k0 => 0 | .ka => 1 | .kna => 2 | .k1 => 3 := by rfl

theorem toFin_injective : Function.Injective toFin := fun x y h ↦ by
  cases x <;> cases y <;> cases h <;> rfl

instance instFintype : Fintype K4 := ⟨{.k0, .ka, .kna, .k1}, fun x ↦ by cases x <;> decide⟩
instance instInhabited : Inhabited K4 := ⟨.k0⟩
instance instNontrivial : Nontrivial K4 := ⟨⟨.k0, .k1, by decide⟩⟩

/-- Kleene involution on `K4` (`0 ↔ 1`, `a ↔ ¬a`). -/
def neg : K4 → K4
  | .k0 => .k1 | .ka => .kna | .kna => .ka | .k1 => .k0

theorem neg_def (x : K4) :
    x.neg = match x with | .k0 => .k1 | .ka => .kna | .kna => .ka | .k1 => .k0 := by rfl
@[simp, grind =] theorem neg_k0 : neg .k0 = .k1 := by rfl
@[simp, grind =] theorem neg_ka : neg .ka = .kna := by rfl
@[simp, grind =] theorem neg_kna : neg .kna = .ka := by rfl
@[simp, grind =] theorem neg_k1 : neg .k1 = .k0 := by rfl

instance instLinearOrder : LinearOrder K4 where
  __ := PartialOrder.lift toFin toFin_injective
  le_total a b := le_total a.toFin b.toFin
  toDecidableLE a b := inferInstanceAs (Decidable (a.toFin ≤ b.toFin))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (a.toFin < b.toFin))

instance instBoundedOrder : BoundedOrder K4 where
  bot := .k0; bot_le a := by cases a <;> decide
  top := .k1; le_top a := by cases a <;> decide

instance instKleeneLattice : KleeneLattice K4 where
  __ := (inferInstance : DistribLattice K4); __ := (inferInstance : BoundedOrder K4)
  inv := neg
  inv_antitone a b hab := by cases a <;> cases b <;> revert hab <;> decide
  inv_inv a := by cases a <;> rfl
  kleene_cond a b := by cases a <;> cases b <;> decide

instance instStructureClassicalPropLang : classicalPropLang.Structure K4 where
  funMap
    | .andSym, xs => min (xs 0) (xs 1)
    | .orSym, xs => max (xs 0) (xs 1)
    | .negSym, xs => neg (xs 0)
  RelMap r _ := isEmptyElim r

@[simp, grind =] theorem semAnd_eq (x y : K4) :
    semAnd (LHom.id classicalPropLang) x y = min x y := by rfl
@[simp, grind =] theorem semOr_eq (x y : K4) :
    semOr (LHom.id classicalPropLang) x y = max x y := by rfl
@[simp, grind =] theorem semNeg_eq (x : K4) :
    semNeg (LHom.id classicalPropLang) x = neg x := by rfl

end K4

private def tvAnd : ThreeVal → ThreeVal → ThreeVal
  | .zero, _ => .zero | _, .zero => .zero
  | .half, _ => .half | _, .half => .half | .one, .one => .one
private def tvOr : ThreeVal → ThreeVal → ThreeVal
  | .one, _ => .one | _, .one => .one
  | .half, _ => .half | _, .half => .half | .zero, .zero => .zero
private lemma threeVal_min_eq_tvAnd (x y : ThreeVal) : min x y = tvAnd x y := by
  cases x <;> cases y <;> simp [tvAnd]
private lemma threeVal_max_eq_tvOr (x y : ThreeVal) : max x y = tvOr x y := by
  cases x <;> cases y <;> simp [tvOr]
private def k4ToThreeVal : K4 → Fin 2 → ThreeVal
  | .k0 => ![.zero, .zero] | .ka => ![.zero, .half]
  | .kna => ![.one, .half] | .k1 => ![.one, .one]
private lemma k4ToThreeVal_min (x y : K4) (i : Fin 2) :
    k4ToThreeVal (min x y) i = tvAnd (k4ToThreeVal x i) (k4ToThreeVal y i) := by
  cases x <;> cases y <;> fin_cases i <;> decide
private lemma k4ToThreeVal_max (x y : K4) (i : Fin 2) :
    k4ToThreeVal (max x y) i = tvOr (k4ToThreeVal x i) (k4ToThreeVal y i) := by
  cases x <;> cases y <;> fin_cases i <;> decide
private lemma k4ToThreeVal_neg (x : K4) (i : Fin 2) :
    k4ToThreeVal (K4.neg x) i = (k4ToThreeVal x i).neg := by cases x <;> fin_cases i <;> decide
private lemma fun_fin2_comp {α : Type*} {β : Type*} (f : α → β) (xs : Fin 2 → α) :
    (fun j : Fin 2 ↦ f (xs j)) = ![f (xs 0), f (xs 1)] := by funext j; fin_cases j <;> rfl
private lemma fun_fin1_comp {α : Type*} {β : Type*} (f : α → β) (xs : Fin 1 → α) :
    (fun j : Fin 1 ↦ f (xs j)) = ![f (xs 0)] := by funext j; fin_cases j; rfl

/-- Embedding `K4 ↪ (Fin 2 → M)` sending `0 ↦ (0, 0)`, `a ↦ (0, ½)`, `¬a ↦ (1, ½)`, `1 ↦ (1, 1)`
for any subclassical `classicalPropLang`-matrix `M` with Strong Kleene `∧` and `∨` tables. -/
noncomputable def k4EmbedToPiFinTwo (M : classicalPropLang.LogicalMatrix.{0, 0, w})
    (hM : IsSubclassicalMatrix (LHom.id classicalPropLang) M)
    (hAnd : ∀ x y : ThreeVal, semAnd (LHom.id _)
        (threeValEquiv M (LHom.id _) hM x) (threeValEquiv M (LHom.id _) hM y) =
      threeValEquiv M (LHom.id _) hM (min x y))
    (hOr : ∀ x y : ThreeVal, semOr (LHom.id _)
        (threeValEquiv M (LHom.id _) hM x) (threeValEquiv M (LHom.id _) hM y) =
      threeValEquiv M (LHom.id _) hM (max x y)) :
    K4 ↪[classicalPropLang] (Fin 2 → M) where
  toFun k i := threeValEquiv M (LHom.id _) hM (k4ToThreeVal k i)
  inj' x y h := by
    have h0 := (threeValEquiv M (LHom.id _) hM).injective (congr_fun h 0)
    have h1 := (threeValEquiv M (LHom.id _) hM).injective (congr_fun h 1)
    cases x <;> cases y <;> first | rfl | exact False.elim (by revert h0 h1; decide)
  map_fun' {n} f xs := by
    cases f with
    | andSym =>
      funext i; rw [pi_funMap_apply]; dsimp only [Function.comp_def]; rw [fun_fin2_comp]
      change threeValEquiv M (LHom.id _) hM (k4ToThreeVal (min (xs 0) (xs 1)) i) =
        semAnd (LHom.id _) _ _
      rw [k4ToThreeVal_min, ← threeVal_min_eq_tvAnd, ← hAnd]
    | orSym =>
      funext i; rw [pi_funMap_apply]; dsimp only [Function.comp_def]; rw [fun_fin2_comp]
      change threeValEquiv M (LHom.id _) hM (k4ToThreeVal (max (xs 0) (xs 1)) i) =
        semOr (LHom.id _) _ _
      rw [k4ToThreeVal_max, ← threeVal_max_eq_tvOr, ← hOr]
    | negSym =>
      funext i; rw [pi_funMap_apply]; dsimp only [Function.comp_def]; rw [fun_fin1_comp]
      change threeValEquiv M (LHom.id _) hM (k4ToThreeVal (K4.neg (xs 0)) i) =
        semNeg (LHom.id _) _
      rw [k4ToThreeVal_neg, semNeg_threeValEquiv]
  map_rel' r _ := isEmptyElim r

private lemma truthLE_iff_semAnd_eq_of_min {M : classicalPropLang.LogicalMatrix.{0, 0, w}}
    (hM : IsSubclassicalMatrix (LHom.id classicalPropLang) M)
    (hAnd : ∀ x y : ThreeVal, semAnd (LHom.id _)
        (threeValEquiv M (LHom.id _) hM x) (threeValEquiv M (LHom.id _) hM y) =
      threeValEquiv M (LHom.id _) hM (min x y))
    (a b : M) :
    truthLE M (LHom.id _) hM a b ↔ semAnd (LHom.id _) a b = a := by
  let g0 := LHom.id classicalPropLang; let e := threeValEquiv M g0 hM
  obtain ⟨x, rfl⟩ := e.surjective a; obtain ⟨y, rfl⟩ := e.surjective b
  rw [truthLE_threeValEquiv_iff, hAnd x y, e.injective.eq_iff]; exact min_eq_left_iff.symm

/-- For any embedding `K4 ≃ C ≤ I → M` into a Strong-Kleene-`∧` matrix, `𝔅^{K₄} ⊆ {0, 1}`. -/
theorem boolSkeleton_k4_subset {M : classicalPropLang.LogicalMatrix.{0, 0, w}}
    (hM : IsSubclassicalMatrix (LHom.id classicalPropLang) M)
    (hAnd : ∀ x y : ThreeVal, semAnd (LHom.id _)
        (threeValEquiv M (LHom.id _) hM x) (threeValEquiv M (LHom.id _) hM y) =
      threeValEquiv M (LHom.id _) hM (min x y))
    {I : Type w'} {C : classicalPropLang.Substructure (I → M)}
    (h : K4 ≃[classicalPropLang] C) {z : K4}
    (hz : z ∈ boolSkeleton M (LHom.id classicalPropLang) hM h) : z = .k0 ∨ z = .k1 := by
  let g0 := LHom.id classicalPropLang; let w0 : K4 := semAnd g0 z (semNeg g0 z)
  have hw0_coe : ((h w0 : C) : I → M) = fun _ ↦ zeroVal M g0 hM :=
    semAnd_semNeg_coe_of_mem_boolSkeleton hM hz
  have hw0_min : semAnd g0 w0 .k0 = w0 := h.injective <| Subtype.ext <| funext fun i ↦ by
    rw [map_semAnd g0 h, coe_semAnd, pi_semAnd, hw0_coe]
    obtain ⟨y, hy⟩ := (threeValEquiv M g0 hM).surjective (((h .k0 : C) : I → M) i)
    change semAnd g0 (zeroVal M g0 hM) (((h .k0 : C) : I → M) i) = zeroVal M g0 hM
    rw [← hy, ← threeValEquiv_zero M g0 hM, hAnd .zero y, min_eq_left (ThreeVal.zero_le y)]
  have hw0_eq : w0 = .k0 := hw0_min.symm.trans (by cases w0 <;> decide)
  cases z
  · exact Or.inl rfl
  · exfalso; have hk : semAnd g0 K4.ka (semNeg g0 K4.ka) = K4.k0 := hw0_eq; revert hk; decide
  · exfalso; have hk : semAnd g0 K4.kna (semNeg g0 K4.kna) = K4.k0 := hw0_eq; revert hk; decide
  · exact Or.inr rfl

/-- `K4` admits no complete Boolean conucleus relative to any Strong-Kleene-`∧` matrix `M`. -/
theorem not_exists_completeBooleanConucleus_k4 {M : classicalPropLang.LogicalMatrix.{0, 0, w}}
    (hM : IsSubclassicalMatrix (LHom.id classicalPropLang) M)
    (hAnd : ∀ x y : ThreeVal, semAnd (LHom.id _)
        (threeValEquiv M (LHom.id _) hM x) (threeValEquiv M (LHom.id _) hM y) =
      threeValEquiv M (LHom.id _) hM (min x y))
    {I : Type w'} {C : classicalPropLang.Substructure (I → M)}
    (h : K4 ≃[classicalPropLang] C) (σ : K4 → K4) :
    ¬ (IsBooleanConucleus M (LHom.id classicalPropLang) hM h σ ∧
      IsCompleteConucleus M (LHom.id classicalPropLang) hM h σ) := by
  rintro ⟨hBool, hComp⟩; let g0 := LHom.id classicalPropLang
  have hle_iff : ∀ x y : K4, isoTruthLE M g0 hM h x y ↔ semAnd g0 x y = x := fun x y ↦ by
    rw [isoTruthLE_iff, piTruthLE_iff]
    refine ⟨fun hle ↦ h.injective (Subtype.ext (funext fun i ↦ ?_)), fun heq i ↦ ?_⟩
    · rw [map_semAnd g0 h, coe_semAnd, pi_semAnd]
      exact (truthLE_iff_semAnd_eq_of_min hM hAnd _ _).mp (hle i)
    · rw [truthLE_iff_semAnd_eq_of_min hM hAnd, ← pi_semAnd, ← coe_semAnd, ← map_semAnd g0 h,
        heq]
  have hσ_eq : ∀ z : K4, (semAnd g0 .k1 z ≠ .k1) → σ z = .k0 := fun z hz ↦ by
    rcases boolSkeleton_k4_subset hM hAnd h (hBool.apply_mem_boolSkeleton z) with h0 | h1
    · exact h0
    · exfalso; have hle := hBool.isConucleus.le_self z; rw [h1, hle_iff] at hle; exact hz hle
  have hσ_ka : σ .ka = .k0 := hσ_eq .ka (by decide)
  have hσ_kna : σ .kna = .k0 := hσ_eq .kna (by decide)
  exact separating_of_complete_boolean_conucleus hM hBool hComp
    (a := K4.ka) (b := K4.kna) (by decide) (hσ_ka.trans hσ_kna.symm) (by simp [hσ_ka, hσ_kna])

theorem k4_mem_classISP_of_skTables (M : classicalPropLang.LogicalMatrix.{0, 0, 0})
    (hM : IsSubclassicalMatrix (LHom.id classicalPropLang) M)
    (hAnd : ∀ x y : ThreeVal, semAnd (LHom.id _)
        (threeValEquiv M (LHom.id _) hM x) (threeValEquiv M (LHom.id _) hM y) =
      threeValEquiv M (LHom.id _) hM (min x y))
    (hOr : ∀ x y : ThreeVal, semOr (LHom.id _)
        (threeValEquiv M (LHom.id _) hM x) (threeValEquiv M (LHom.id _) hM y) =
      threeValEquiv M (LHom.id _) hM (max x y)) :
    Bundled.of (c := classicalPropLang.Structure) K4 ∈
      classISP {Bundled.of (c := classicalPropLang.Structure) M} :=
  mem_classISP_singleton_iff_embedding.mpr ⟨Fin 2, ⟨k4EmbedToPiFinTwo M hM hAnd hOr⟩⟩

theorem k4_mem_algClass_of_skTables (M : classicalPropLang.LogicalMatrix.{0, 0, 0})
    (hM : IsSubclassicalMatrix (LHom.id classicalPropLang) M)
    (hAnd : ∀ x y : ThreeVal, semAnd (LHom.id _)
        (threeValEquiv M (LHom.id _) hM x) (threeValEquiv M (LHom.id _) hM y) =
      threeValEquiv M (LHom.id _) hM (min x y))
    (hOr : ∀ x y : ThreeVal, semOr (LHom.id _)
        (threeValEquiv M (LHom.id _) hM x) (threeValEquiv M (LHom.id _) hM y) =
      threeValEquiv M (LHom.id _) hM (max x y))
    (Var : Type uV) :
    Bundled.of (c := classicalPropLang.Structure) K4 ∈ (M.logic Var).algClass.{0, 0, uV, 0} :=
  classISP_subset_algClass_of_isSubclassicalMatrix M (LHom.id classicalPropLang) hM Var
    (k4_mem_classISP_of_skTables M hM hAnd hOr)

theorem not_admitsCompleteBooleanConucleus_k4 (M : classicalPropLang.LogicalMatrix.{0, 0, 0})
    (hM : IsSubclassicalMatrix (LHom.id classicalPropLang) M)
    (hAnd : ∀ x y : ThreeVal, semAnd (LHom.id _)
        (threeValEquiv M (LHom.id _) hM x) (threeValEquiv M (LHom.id _) hM y) =
      threeValEquiv M (LHom.id _) hM (min x y)) :
    ¬ AdmitsCompleteBooleanConucleus M (LHom.id classicalPropLang) hM K4 := by
  rw [admitsCompleteBooleanConucleus_iff]; rintro ⟨_, _, h, σ, hBC⟩
  exact not_exists_completeBooleanConucleus_k4 hM hAnd h σ hBC

theorem not_admitsExternalStructure_k4 (M : classicalPropLang.LogicalMatrix.{0, 0, 0})
    (hM : IsSubclassicalMatrix (LHom.id classicalPropLang) M)
    (hAnd : ∀ x y : ThreeVal, semAnd (LHom.id _)
        (threeValEquiv M (LHom.id _) hM x) (threeValEquiv M (LHom.id _) hM y) =
      threeValEquiv M (LHom.id _) hM (min x y))
    (Var : Type uV) [Infinite Var] :
    ¬ AdmitsExternalStructure M (LHom.id classicalPropLang) hM Var K4 := by
  rw [admitsExternalStructure_iff_admitsCompleteBooleanConucleus]
  exact not_admitsCompleteBooleanConucleus_k4 M hM hAnd

end FourElementKleeneChain

/-! ### 2. Kernel Intersection Characterization and Kleene-Type Conucleus Criterion -/

section KleeneConucleus

variable {L : Language.{u, v}}

private lemma coe_h_funMap {M : L.LogicalMatrix.{u, v, w}} {I : Type w'}
    {C : L.Substructure (I → M)} {B : Type w₁} [L.Structure B] (h : B ≃[L] C) {n : ℕ}
    (f : L.Functions n) (xs : Fin n → B) (i : I) :
    ((h (Structure.funMap f xs) : C) : I → M) i =
      Structure.funMap (L := L) f (fun j ↦ ((h (xs j) : C) : I → M) i) := by
  rw [h.map_fun f xs]; exact congr_fun (HomClass.map_fun C.subtype f (fun j ↦ h (xs j))) i

/-- Kernel-intersection characterization of `ISP({B})` (Burris–Sankappanavar). -/
theorem mem_classISP_iff_exists_hom_iInf_ker_eq_bot [L.IsAlgebraic]
    {A B : Bundled.{w} L.Structure} :
    A ∈ classISP {B} ↔
      ∃ (I : Type w) (h : I → (A →[L] B)), (⨅ i, Congruence.ker (h i)) = ⊥ :=
  FirstOrder.Language.mem_classISP_singleton_iff_exists_hom_iInf_ker_eq_bot

/-- Under `0 ∨_g ½ ≠ 0`, `B` admits an `Alg(Lᵉ)`-expansion iff `B ≃[L] C ≤ I → M` carries a
Boolean conucleus `σ` satisfying `x ≼_B σ x ∨_g ¬_g x`. -/
theorem admitsExternalStructure_iff_exists_booleanConucleus_le_or_neg [L.IsAlgebraic]
    (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M)
    (hor : semOr g (zeroVal M g hM) (halfVal M g hM) ≠ zeroVal M g hM)
    {Var : Type uV} [Infinite Var] (B : Type w) [L.Structure B] :
    AdmitsExternalStructure M g hM Var B ↔
      ∃ (I : Type w) (C : L.Substructure (I → M)) (h : B ≃[L] C) (σ : B → B),
        IsBooleanConucleus M g hM h σ ∧
          ∀ x : B, isoTruthLE M g hM h x (semOr g (σ x) (semNeg g x)) := by
  let Me := externalMatrix M g hM; let _ := Classical.typeDecidableEq M
  refine ⟨fun hExt ↦ ?_, fun hCon ↦ ?_⟩
  · obtain ⟨I, C, h, σ, hBool, hComp⟩ := (admitsCompleteBooleanConucleus_iff M g hM B).mp
      ((admitsExternalStructure_iff_admitsCompleteBooleanConucleus M g hM B).mp hExt)
    have hΔ := conucleus_eq_deltaOneOp_of_complete_boolean hM hBool hComp
    refine ⟨I, C, h, σ, hBool, fun x ↦ (isoTruthLE_iff M g hM h).mpr
      ((piTruthLE_iff M g hM).mpr fun i ↦ ?_)⟩
    rw [map_semOr g h, map_semNeg g h, coe_semOr, coe_semNeg, pi_semOr, pi_semNeg, hΔ x]
    dsimp only
    rcases eq_zeroVal_or_halfVal_or_oneVal M g hM (((h x : C) : I → M) i) with ha | ha | ha <;>
      rw [ha]
    · rw [deltaOneOp_zeroVal, semNeg_zeroVal, semOr_zeroVal_oneVal]; exact zeroVal_truthLE M g hM _
    · rw [deltaOneOp_halfVal, semNeg_halfVal, truthLE_def, threeValEquiv_symm_halfVal]
      have hne : ((threeValEquiv M g hM).symm (semOr g (zeroVal M g hM) (halfVal M g hM))) ≠
          .zero := fun hz ↦ hor ((threeValEquiv M g hM).symm.injective
        (hz.trans (threeValEquiv_symm_zeroVal M g hM).symm))
      cases hc : (threeValEquiv M g hM).symm (semOr g (zeroVal M g hM) (halfVal M g hM))
      · exact False.elim (hne hc)
      · exact le_rfl
      · exact ThreeVal.half_le_one
    · rw [deltaOneOp_oneVal, semNeg_oneVal, semOr_oneVal_zeroVal]; exact truthLE_refl M g hM _
  · rcases hCon with ⟨I, C, h, σ, hBool, hle⟩
    rw [admitsExternalStructure_iff_exists_withDeltaOne,
      algClass_externalLogic_eq_classISP M g hM Var]
    let π : I → (WithDeltaOne L B σ →[ExternalLang L] Me) := fun i ↦
      { toFun := fun x ↦ (externalToBase M g hM).symm (((h x.val : C) : I → M) i)
        map_fun' := fun {n} f xs ↦ by
          cases f with
          | base f₀ =>
            apply (externalToBase M g hM).injective; rw [externalToBase_funMap_base]
            simp only [WithDeltaOne.val_funMap_base, Function.comp_apply, Equiv.apply_symm_apply]
            exact coe_h_funMap h f₀ (fun j ↦ (xs j).val) i
          | deltaOneSym =>
            let b : B := (xs 0).val
            have hxs : xs = ![xs 0] := funext fun k ↦ by rw [Fin.eq_zero k]; rfl
            have hval : (Structure.funMap (L := ExternalLang L)
                ExternalFunc.deltaOneSym xs).val = σ b := by
              rw [hxs, ← semDeltaOne_def, WithDeltaOne.val_semDeltaOne]
            have hcomp : ((fun x ↦ (externalToBase M g hM).symm (((h x.val : C) : I → M) i)) ∘
                xs) = ![(externalToBase M g hM).symm (((h b : C) : I → M) i)] :=
              funext fun k ↦ by rw [Function.comp_apply, Fin.eq_zero k]; rfl
            have hrhs : Structure.funMap (L := ExternalLang L) ExternalFunc.deltaOneSym
                ((fun x ↦ (externalToBase M g hM).symm (((h x.val : C) : I → M) i)) ∘ xs) =
                semDeltaOne (L := L) ((externalToBase M g hM).symm (((h b : C) : I → M) i)) := by
              rw [hcomp, ← semDeltaOne_def]
            apply (externalToBase M g hM).injective
            rw [Equiv.apply_symm_apply, hval, hrhs, externalToBase_semDeltaOne,
              Equiv.apply_symm_apply]
            have hs_bool := (mem_boolSkeletonPower_iff M g hM).mp
              ((mem_boolSkeleton_iff M g hM h).mp (hBool.apply_mem_boolSkeleton b)) i
            have hs_le := (piTruthLE_iff M g hM).mp
              ((isoTruthLE_iff M g hM h).mp (hBool.isConucleus.le_self b)) i
            have ha_le : truthLE M g hM (((h b : C) : I → M) i)
                (semOr g (((h (σ b) : C) : I → M) i) (semNeg g (((h b : C) : I → M) i))) := by
              have hi := (piTruthLE_iff M g hM).mp ((isoTruthLE_iff M g hM h).mp (hle b)) i
              rwa [map_semOr g h, map_semNeg g h, coe_semOr, coe_semNeg, pi_semOr,
                pi_semNeg] at hi
            rcases eq_zeroVal_or_halfVal_or_oneVal M g hM (((h b : C) : I → M) i) with
              ha | ha | ha <;> rw [ha] at hs_le ha_le ⊢
            · rw [deltaOneOp_zeroVal]; rwa [truthLE_zeroVal_iff hM] at hs_le
            · rw [deltaOneOp_halfVal]; rw [truthLE_halfVal_iff hM] at hs_le
              rcases hs_bool with hs0 | hs1
              · exact hs0
              · rw [hs1] at hs_le; rcases hs_le with hz | hh
                · exact absurd hz.symm (zeroVal_ne_oneVal M g hM)
                · exact absurd hh (oneVal_ne_halfVal M g hM)
            · rw [deltaOneOp_oneVal]; rw [semNeg_oneVal, oneVal_truthLE_iff hM] at ha_le
              rcases hs_bool with hs0 | hs1
              · rw [hs0, semOr_zeroVal_zeroVal] at ha_le
                exact absurd ha_le (zeroVal_ne_oneVal M g hM)
              · exact hs1
        map_rel' := fun {_} r _ ↦ isEmptyElim r }
    have hker : (⨅ i, Congruence.ker (π i)) = ⊥ := eq_bot_iff.mpr fun x y hxy ↦
      Congruence.bot_rel.mpr <| WithDeltaOne.ext <| h.injective <| Subtype.ext <| funext fun i ↦
        (externalToBase M g hM).symm.injective
          ((Congruence.ker_rel (π i)).mp (Congruence.iInf_rel.mp hxy i))
    exact ⟨σ, mem_classISP_singleton_of_iInf_ker_eq_bot
      (A := Bundled.of (c := (ExternalLang L).Structure) (WithDeltaOne L B σ))
      (B := Bundled.of (c := (ExternalLang L).Structure) Me) π hker⟩

/-- Specialization of the Kleene-type criterion whenever `0 ∨_g ½ = ½` (`K₃`, `LP`, `B`, `PWK`,
`RM₃`). -/
theorem admitsExternalStructure_iff_exists_booleanConucleus_le_or_neg_of_semOr_zero_half_eq_half
    [L.IsAlgebraic] (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M)
    (hor : semOr g (zeroVal M g hM) (halfVal M g hM) = halfVal M g hM)
    {Var : Type uV} [Infinite Var] (B : Type w) [L.Structure B] :
    AdmitsExternalStructure M g hM Var B ↔
      ∃ (I : Type w) (C : L.Substructure (I → M)) (h : B ≃[L] C) (σ : B → B),
        IsBooleanConucleus M g hM h σ ∧
          ∀ x : B, isoTruthLE M g hM h x (semOr g (σ x) (semNeg g x)) :=
  admitsExternalStructure_iff_exists_booleanConucleus_le_or_neg M g hM
    (by rw [hor]; exact halfVal_ne_zeroVal M g hM) B

end KleeneConucleus

section NonVacuityCheck

private instance instStructureThreeValWitness : classicalPropLang.Structure ThreeVal where
  funMap
    | .andSym, xs => tvAnd (xs 0) (xs 1)
    | .orSym, xs => tvOr (xs 0) (xs 1)
    | .negSym, xs => (xs 0).neg
  RelMap r _ := isEmptyElim r

private def skWitnessMatrix : classicalPropLang.LogicalMatrix.{0, 0, 0} :=
  LogicalMatrix.of classicalPropLang ThreeVal {.one}

private theorem skWitness_isSubclassical :
    IsSubclassicalMatrix (LHom.id classicalPropLang) skWitnessMatrix := by
  have hFin : Finite skWitnessMatrix := inferInstanceAs (Finite ThreeVal)
  rw [isSubclassicalMatrix_iff]
  refine ⟨hFin, ThreeVal.nat_card, isMatrixSubreduct_iff.mpr ⟨?_, ?_⟩, fun a ↦ ThreeVal.neg_neg a⟩
  · refine
      { toFun := fun b ↦ ThreeVal.ofBool (b : Bool)
        inj' := fun _ _ h ↦ ThreeVal.ofBool_injective h
        map_fun' := fun {n} f xs ↦ by
          cases f with
          | andSym =>
            change ThreeVal.ofBool ((xs 0 : Bool) && (xs 1 : Bool)) =
              tvAnd (ThreeVal.ofBool (xs 0)) (ThreeVal.ofBool (xs 1))
            cases xs 0 <;> cases xs 1 <;> rfl
          | orSym =>
            change ThreeVal.ofBool ((xs 0 : Bool) || (xs 1 : Bool)) =
              tvOr (ThreeVal.ofBool (xs 0)) (ThreeVal.ofBool (xs 1))
            cases xs 0 <;> cases xs 1 <;> rfl
          | negSym =>
            change ThreeVal.ofBool (!(xs 0 : Bool)) = (ThreeVal.ofBool (xs 0)).neg
            cases xs 0 <;> rfl
        map_rel' := fun r _ ↦ isEmptyElim r }
  · ext b; change (b = true) ↔ (ThreeVal.ofBool b = .one); cases b <;> simp

/-- Unconditional non-vacuity witness for the Kleene-type conucleus criterion (`0 ∨ ½ = ½`). -/
theorem skWitness_nonvacuous :
    ∃ (M : classicalPropLang.LogicalMatrix.{0, 0, 0})
      (hM : IsSubclassicalMatrix (LHom.id classicalPropLang) M),
      Bundled.of (c := classicalPropLang.Structure) K4 ∈ (M.logic ℕ).algClass.{0, 0, 0, 0} ∧
        ¬ AdmitsExternalStructure M (LHom.id classicalPropLang) hM ℕ K4 ∧
        semOr (LHom.id classicalPropLang) (zeroVal M (LHom.id _) hM) (halfVal M (LHom.id _) hM) =
          halfVal M (LHom.id _) hM := by
  classical
  have h0 : zeroVal skWitnessMatrix (LHom.id _) skWitness_isSubclassical = .zero :=
    (zeroVal_eq skWitness_isSubclassical (by change ThreeVal.neg .zero ≠ .zero; decide)
      (by change (.zero : ThreeVal) ∉ ({.one} : Set ThreeVal); simp)).symm
  have h1 : oneVal skWitnessMatrix (LHom.id _) skWitness_isSubclassical = .one :=
    (oneVal_eq skWitness_isSubclassical (by change ThreeVal.neg .one ≠ .one; decide)
      (by change (.one : ThreeVal) ∈ ({.one} : Set ThreeVal); simp)).symm
  have hh : halfVal skWitnessMatrix (LHom.id _) skWitness_isSubclassical = .half :=
    (halfVal_eq skWitness_isSubclassical rfl).symm
  have heq : ∀ x : ThreeVal,
      threeValEquiv skWitnessMatrix (LHom.id _) skWitness_isSubclassical x = x := fun x ↦ by
    cases x <;> [exact h0; exact hh; exact h1]
  have hAnd : ∀ x y : ThreeVal, semAnd (LHom.id classicalPropLang)
        (threeValEquiv skWitnessMatrix (LHom.id _) skWitness_isSubclassical x)
        (threeValEquiv skWitnessMatrix (LHom.id _) skWitness_isSubclassical y) =
      threeValEquiv skWitnessMatrix (LHom.id _) skWitness_isSubclassical (min x y) := fun x y ↦ by
    rw [heq, heq, heq]; change tvAnd x y = min x y; exact (threeVal_min_eq_tvAnd x y).symm
  have hOr : ∀ x y : ThreeVal, semOr (LHom.id classicalPropLang)
        (threeValEquiv skWitnessMatrix (LHom.id _) skWitness_isSubclassical x)
        (threeValEquiv skWitnessMatrix (LHom.id _) skWitness_isSubclassical y) =
      threeValEquiv skWitnessMatrix (LHom.id _) skWitness_isSubclassical (max x y) := fun x y ↦ by
    rw [heq, heq, heq]; change tvOr x y = max x y; exact (threeVal_max_eq_tvOr x y).symm
  refine ⟨skWitnessMatrix, skWitness_isSubclassical,
    k4_mem_algClass_of_skTables skWitnessMatrix skWitness_isSubclassical hAnd hOr ℕ,
    not_admitsExternalStructure_k4 skWitnessMatrix skWitness_isSubclassical hAnd ℕ, ?_⟩
  rw [h0, hh]; rfl

end NonVacuityCheck

end Papers.arxiv_2502_08257
