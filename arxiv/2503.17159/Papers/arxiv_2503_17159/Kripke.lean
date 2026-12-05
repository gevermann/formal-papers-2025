module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonte Deakin and Ian Shillito,
   "Bi-intuitionistic logics through the abstract algebraic logic lens", arXiv:2503.17159v1
   (DeakinShillito.tex), https://arxiv.org/abs/2503.17159.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Order.UpperLower.CompleteLattice
public import Papers.arxiv_2503_17159.Syntax

/-!
# Bi-Intuitionistic Kripke Semantics, n-Bisimulation, and Completeness

Relational Kripke models (`KripkeModel`), persistent bi-intuitionistic forcing
(`KripkeModel.forces`, `KripkeModel.forces.mono`), zig-zag reachability (`zigzag`, `zigzagIter`,
`connected`) with the jellyfish characterization (`forces_dnIter_iff`), depth-bounded
`n`-bisimulation (`NBisim`, `NBisim.forces_iff`), local and global semantic consequence
(`locConseq`, `globConseq`), and canonical prime-theory soundness and completeness for `wBIHPrv`
and `sBIHPrv` (`wBIHPrv_iff_locConseq`, `sBIHPrv_iff_globConseq`).

## Main declarations

- `Papers.arxiv_2503_17159.KripkeModel`,
  `Papers.arxiv_2503_17159.KripkeModel.instPreorderWorld`,
  `Papers.arxiv_2503_17159.KripkeModel.mkOfMono`,
  `Papers.arxiv_2503_17159.KripkeModel.forces`,
  `Papers.arxiv_2503_17159.KripkeModel.forces_dn`,
  `Papers.arxiv_2503_17159.KripkeModel.forces_congr`,
  `Papers.arxiv_2503_17159.KripkeModel.forces.mono`.
- `Papers.arxiv_2503_17159.KripkeModel.zigzag`,
  `Papers.arxiv_2503_17159.KripkeModel.zigzagIter`,
  `Papers.arxiv_2503_17159.KripkeModel.connected`,
  `Papers.arxiv_2503_17159.KripkeModel.equivalence_connected`,
  `Papers.arxiv_2503_17159.KripkeModel.forces_dnIter_iff`.
- `Papers.arxiv_2503_17159.KripkeModel.NBisim`,
  `Papers.arxiv_2503_17159.KripkeModel.NBisim.refl`,
  `Papers.arxiv_2503_17159.KripkeModel.NBisim.symm`,
  `Papers.arxiv_2503_17159.KripkeModel.NBisim.antitone`,
  `Papers.arxiv_2503_17159.KripkeModel.NBisim.forces_iff`.
- `Papers.arxiv_2503_17159.locConseq`, `Papers.arxiv_2503_17159.globConseq`,
  `Papers.arxiv_2503_17159.BiIntAxiom.forces`,
  `Papers.arxiv_2503_17159.wBIHPrv.locConseq`,
  `Papers.arxiv_2503_17159.sBIHPrv.globConseq`.
- `Papers.arxiv_2503_17159.disjList`, `Papers.arxiv_2503_17159.PrimeWTheory`,
  `Papers.arxiv_2503_17159.WPairConsistent`,
  `Papers.arxiv_2503_17159.exists_primeWTheory_separating`,
  `Papers.arxiv_2503_17159.canonicalWModel`,
  `Papers.arxiv_2503_17159.canonicalWModel_forces_iff`,
  `Papers.arxiv_2503_17159.wBIHPrv_iff_locConseq`,
  `Papers.arxiv_2503_17159.KripkeModel.connectedComponent`,
  `Papers.arxiv_2503_17159.KripkeModel.forces_connectedComponent_iff`,
  `Papers.arxiv_2503_17159.sBIHPrv_iff_globConseq`.

## Source correspondence

- `DeakinShillito.tex` (`arXiv:2503.17159v1`):
  - `\label{DefForcBiInt}`: `Papers.arxiv_2503_17159.KripkeModel`,
    `Papers.arxiv_2503_17159.KripkeModel.mkOfMono`,
    `Papers.arxiv_2503_17159.KripkeModel.forces`,
    `Papers.arxiv_2503_17159.locConseq`, `Papers.arxiv_2503_17159.globConseq`.
  - `\label{def:zigzag}`: `Papers.arxiv_2503_17159.KripkeModel.zigzag`,
    `Papers.arxiv_2503_17159.KripkeModel.zigzagIter`,
    `Papers.arxiv_2503_17159.KripkeModel.connected`.
  - `\label{lem:jellyfish}`: `Papers.arxiv_2503_17159.KripkeModel.forces_dnIter_iff`.
  - `\label{BILPers}`: `Papers.arxiv_2503_17159.KripkeModel.forces.mono`.
  - `\label{def:nbisim}`: `Papers.arxiv_2503_17159.KripkeModel.NBisim`.
  - `\label{lem:depthnbisim}`: `Papers.arxiv_2503_17159.KripkeModel.NBisim.forces_iff`.
  - `\label{thm:soundcomplkripke}`: `Papers.arxiv_2503_17159.wBIHPrv.locConseq`,
    `Papers.arxiv_2503_17159.sBIHPrv.globConseq`,
    `Papers.arxiv_2503_17159.disjList`, `Papers.arxiv_2503_17159.PrimeWTheory`,
    `Papers.arxiv_2503_17159.WPairConsistent`,
    `Papers.arxiv_2503_17159.exists_primeWTheory_separating`,
    `Papers.arxiv_2503_17159.canonicalWModel`,
    `Papers.arxiv_2503_17159.canonicalWModel_forces_iff`,
    `Papers.arxiv_2503_17159.wBIHPrv_iff_locConseq`,
    `Papers.arxiv_2503_17159.KripkeModel.connectedComponent`,
    `Papers.arxiv_2503_17159.KripkeModel.forces_connectedComponent_iff`,
    `Papers.arxiv_2503_17159.sBIHPrv_iff_globConseq`.

## Formalization Notes

None.
-/

@[expose] public section

universe w w'

namespace Papers.arxiv_2503_17159

/-! ### Kripke Models and Bi-Intuitionistic Forcing -/

/-- A bi-intuitionistic Kripke model `(World, ≤, val)` with a preordered world set and a
persistent (`UpperSet`) propositional valuation. -/
structure KripkeModel : Type (w + 1) where
  /-- Type of worlds of the Kripke model. -/
  World : Type w
  /-- Accessibility preorder on worlds. -/
  [preorder : Preorder World]
  /-- Persistent propositional variable valuation. -/
  val : ℕ → UpperSet World

namespace KripkeModel

/-- Accessibility preorder instance on `M.World`. -/
instance instPreorderWorld (M : KripkeModel.{w}) : Preorder M.World := M.preorder

/-- Construct a `KripkeModel` from a preorder `World` and a persistent set valuation `I`. -/
def mkOfMono {World : Type w} [Preorder World] (I : ℕ → Set World)
    (hI : ∀ p {u v : World}, u ≤ v → u ∈ I p → v ∈ I p) : KripkeModel.{w} where
  World := World
  val p := ⟨I p, fun _ _ hle hu ↦ hI p hle hu⟩

/-- Definitional equality for `KripkeModel.mkOfMono`. -/
theorem mkOfMono_def {World : Type w} [Preorder World] (I : ℕ → Set World)
    (hI : ∀ p {u v : World}, u ≤ v → u ∈ I p → v ∈ I p) :
    mkOfMono I hI = ⟨World, fun p ↦ ⟨I p, fun _ _ hle hu ↦ hI p hle hu⟩⟩ := rfl

@[simp, grind =] theorem mem_mkOfMono_val {World : Type w} [Preorder World] (I : ℕ → Set World)
    (hI : ∀ p {u v : World}, u ≤ v → u ∈ I p → v ∈ I p) (p : ℕ) (w : World) :
    w ∈ (mkOfMono I hI).val p ↔ w ∈ I p := Iff.rfl

/-- Bi-intuitionistic Kripke forcing `M.forces w φ` (`M, w ⊩ φ`) at world `w : M.World`. -/
def forces (M : KripkeModel.{w}) (w : M.World) (φ : BiIntFormula) : Prop :=
  BiIntFormula.recOn
    (motive := fun _ ↦ M.World → Prop)
    (fun p u ↦ u ∈ M.val p)
    (fun _ ↦ True)
    (fun _ ↦ False)
    (fun _ _ ih₁ ih₂ u ↦ ih₁ u ∧ ih₂ u)
    (fun _ _ ih₁ ih₂ u ↦ ih₁ u ∨ ih₂ u)
    (fun _ _ ih₁ ih₂ u ↦ ∀ v, u ≤ v → ih₁ v → ih₂ v)
    (fun _ _ ih₁ ih₂ u ↦ ∃ v, v ≤ u ∧ ih₁ v ∧ ¬ ih₂ v)
    φ w

/-- Definitional equality for `KripkeModel.forces`. -/
theorem forces_def (M : KripkeModel.{w}) (w : M.World) (φ : BiIntFormula) :
    M.forces w φ =
      BiIntFormula.recOn
        (motive := fun _ ↦ M.World → Prop)
        (fun p u ↦ u ∈ M.val p)
        (fun _ ↦ True)
        (fun _ ↦ False)
        (fun _ _ ih₁ ih₂ u ↦ ih₁ u ∧ ih₂ u)
        (fun _ _ ih₁ ih₂ u ↦ ih₁ u ∨ ih₂ u)
        (fun _ _ ih₁ ih₂ u ↦ ∀ v, u ≤ v → ih₁ v → ih₂ v)
        (fun _ _ ih₁ ih₂ u ↦ ∃ v, v ≤ u ∧ ih₁ v ∧ ¬ ih₂ v)
        φ w := rfl

@[simp, grind =] theorem forces_var (M : KripkeModel.{w}) (w : M.World) (p : ℕ) :
    M.forces w (BiIntFormula.var p) ↔ w ∈ M.val p := Iff.rfl

@[simp] theorem forces_top (M : KripkeModel.{w}) (w : M.World) :
    M.forces w BiIntFormula.top := by simp [forces_def]

@[simp] theorem forces_bot (M : KripkeModel.{w}) (w : M.World) :
    ¬ M.forces w BiIntFormula.bot := by simp [forces_def]

@[simp, grind =] theorem forces_and (M : KripkeModel.{w}) (w : M.World) (φ ψ : BiIntFormula) :
    M.forces w (φ.and ψ) ↔ M.forces w φ ∧ M.forces w ψ := by simp [forces_def]

@[simp, grind =] theorem forces_or (M : KripkeModel.{w}) (w : M.World) (φ ψ : BiIntFormula) :
    M.forces w (φ.or ψ) ↔ M.forces w φ ∨ M.forces w ψ := by simp [forces_def]

@[simp, grind =] theorem forces_imp (M : KripkeModel.{w}) (w : M.World) (φ ψ : BiIntFormula) :
    M.forces w (φ.imp ψ) ↔ ∀ v, w ≤ v → M.forces v φ → M.forces v ψ := by simp [forces_def]

@[simp, grind =] theorem forces_excl (M : KripkeModel.{w}) (w : M.World) (φ ψ : BiIntFormula) :
    M.forces w (φ.excl ψ) ↔ ∃ v, v ≤ w ∧ M.forces v φ ∧ ¬ M.forces v ψ := by simp [forces_def]

@[simp, grind =] theorem forces_neg (M : KripkeModel.{w}) (w : M.World) (φ : BiIntFormula) :
    M.forces w φ.neg ↔ ∀ v, w ≤ v → ¬ M.forces v φ := by
  simp [BiIntFormula.neg_def]

@[simp, grind =] theorem forces_wneg (M : KripkeModel.{w}) (w : M.World) (φ : BiIntFormula) :
    M.forces w φ.wneg ↔ ∃ v, v ≤ w ∧ ¬ M.forces v φ := by
  simp [BiIntFormula.wneg_def]

/-- Forcing characterization of `φ.dn`: every `u ≤ v ≥ w` forces `φ`. -/
@[simp, grind =] theorem forces_dn (M : KripkeModel.{w}) (w : M.World) (φ : BiIntFormula) :
    M.forces w φ.dn ↔ ∀ v u, w ≤ v → u ≤ v → M.forces u φ := by
  classical
  simp only [BiIntFormula.dn_def, forces_neg, forces_wneg, not_exists, not_and, not_not]
  exact ⟨fun h v u hwv huv ↦ h v hwv u huv, fun h v hwv u huv ↦ h v u hwv huv⟩

@[simp, grind =] theorem forces_biimp (M : KripkeModel.{w}) (w : M.World) (φ ψ : BiIntFormula) :
    M.forces w (φ.biimp ψ) ↔ ∀ v, w ≤ v → (M.forces v φ ↔ M.forces v ψ) := by
  simp only [BiIntFormula.biimp_def, forces_and, forces_imp]
  exact ⟨fun ⟨h₁, h₂⟩ v hwv ↦ ⟨h₁ v hwv, h₂ v hwv⟩,
    fun h ↦ ⟨fun v hwv ↦ (h v hwv).mp, fun v hwv ↦ (h v hwv).mpr⟩⟩

@[simp, grind =] theorem forces_conjList (M : KripkeModel.{w}) (w : M.World)
    (l : List BiIntFormula) :
    M.forces w (BiIntFormula.conjList l) ↔ ∀ ψ ∈ l, M.forces w ψ := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- Forcing of `φ` depends only on the valuation restricted to `φ.varSet`. -/
theorem forces_congr {W : Type w} [Preorder W] {V₁ V₂ : ℕ → UpperSet W} {w : W}
    {φ : BiIntFormula} (h : ∀ p ∈ φ.varSet, V₁ p = V₂ p) :
    (KripkeModel.mk W V₁).forces w φ ↔ (KripkeModel.mk W V₂).forces w φ := by
  induction φ using BiIntFormula.induction generalizing w with
  | var p => simp [h p (by simp)]
  | top | bot => simp
  | and _ _ ih₁ ih₂ =>
    simp only [forces_and]
    exact and_congr (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))
  | or _ _ ih₁ ih₂ =>
    simp only [forces_or]
    exact or_congr (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))
  | imp _ _ ih₁ ih₂ =>
    simp only [forces_imp]
    exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr
      (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))
  | excl _ _ ih₁ ih₂ =>
    simp only [forces_excl]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr
      (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (not_congr (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp)))

/-- Persistence of bi-intuitionistic Kripke forcing: `w ≤ v` and `M.forces w φ` imply
`M.forces v φ`. -/
theorem forces.mono {M : KripkeModel.{w}} {w v : M.World} {φ : BiIntFormula}
    (hwv : w ≤ v) (h : M.forces w φ) : M.forces v φ := by
  induction φ using BiIntFormula.induction generalizing w v with
  | var p => exact (M.val p).upper hwv h
  | top => exact forces_top M v
  | bot => exact False.elim h
  | and _ _ ih₁ ih₂ =>
    simp only [forces_and] at h ⊢
    exact ⟨ih₁ hwv h.1, ih₂ hwv h.2⟩
  | or _ _ ih₁ ih₂ =>
    simp only [forces_or] at h ⊢
    exact h.imp (ih₁ hwv) (ih₂ hwv)
  | imp _ _ _ _ =>
    simp only [forces_imp] at h ⊢
    intro u hvu huφ
    exact h u (hwv.trans hvu) huφ
  | excl _ _ _ _ =>
    simp only [forces_excl] at h ⊢
    rcases h with ⟨u, huw, huφ, hunψ⟩
    exact ⟨u, huw.trans hwv, huφ, hunψ⟩

/-! ### Zig-Zag Connectivity and the Jellyfish Lemma -/

/-- One-step zig-zag relation on a Kripke model: `w` and `v` have a common upper bound `u`. -/
def zigzag (M : KripkeModel.{w}) (w v : M.World) : Prop := ∃ u : M.World, w ≤ u ∧ v ≤ u

/-- Definitional equality for `KripkeModel.zigzag`. -/
theorem zigzag_def (M : KripkeModel.{w}) (w v : M.World) :
    M.zigzag w v = ∃ u : M.World, w ≤ u ∧ v ≤ u := rfl

@[simp, grind =] theorem zigzag_iff (M : KripkeModel.{w}) (w v : M.World) :
    M.zigzag w v ↔ ∃ u : M.World, w ≤ u ∧ v ≤ u := Iff.rfl

/-- Reflexivity of `zigzag`. -/
theorem zigzag.refl (M : KripkeModel.{w}) (w : M.World) : M.zigzag w w := ⟨w, le_rfl, le_rfl⟩

/-- Symmetry of `zigzag`. -/
theorem zigzag.symm {M : KripkeModel.{w}} {w v : M.World} (h : M.zigzag w v) : M.zigzag v w :=
  let ⟨u, hwu, hvu⟩ := h; ⟨u, hvu, hwu⟩

/-- Every upward pair `w ≤ v` is zig-zag related. -/
theorem zigzag_of_le {M : KripkeModel.{w}} {w v : M.World} (h : w ≤ v) : M.zigzag w v :=
  ⟨v, h, le_rfl⟩

/-- Every downward pair `v ≤ w` is zig-zag related. -/
theorem zigzag_of_ge {M : KripkeModel.{w}} {w v : M.World} (h : v ≤ w) : M.zigzag w v :=
  ⟨w, le_rfl, h⟩

/-- `n`-step iterated zig-zag reachability `w ↭ⁿ v` on a Kripke model. -/
def zigzagIter (M : KripkeModel.{w}) : ℕ → M.World → M.World → Prop
  | 0, w, v => w = v
  | n + 1, w, v => ∃ u : M.World, M.zigzag w u ∧ zigzagIter M n u v

@[simp, grind =] theorem zigzagIter_zero (M : KripkeModel.{w}) (w v : M.World) :
    M.zigzagIter 0 w v ↔ w = v := Iff.rfl

@[simp, grind =] theorem zigzagIter_succ (M : KripkeModel.{w}) (n : ℕ) (w v : M.World) :
    M.zigzagIter (n + 1) w v ↔ ∃ u : M.World, M.zigzag w u ∧ M.zigzagIter n u v := Iff.rfl

/-- One-step iterated zig-zag coincides with `zigzag`. -/
theorem zigzagIter_one (M : KripkeModel.{w}) (w v : M.World) :
    M.zigzagIter 1 w v ↔ M.zigzag w v := by
  simp

/-- Reflexivity of `n`-step zig-zag reachability `zigzagIter`. -/
theorem zigzagIter.refl (M : KripkeModel.{w}) (n : ℕ) (w : M.World) : M.zigzagIter n w w := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ⟨w, zigzag.refl M w, ih⟩

/-- Transitivity (index-additive concatenation) of `zigzagIter`. -/
theorem zigzagIter.trans {M : KripkeModel.{w}} {m n : ℕ} {w u v : M.World}
    (h₁ : M.zigzagIter m w u) (h₂ : M.zigzagIter n u v) : M.zigzagIter (m + n) w v := by
  induction m generalizing w with
  | zero =>
    rw [zigzagIter_zero] at h₁
    subst h₁
    simpa using h₂
  | succ m ih =>
    rcases h₁ with ⟨x, hwx, hxu⟩
    rw [Nat.succ_add]
    exact ⟨x, hwx, ih hxu⟩

/-- Append one `zigzag` step on the right of a `zigzagIter` path. -/
theorem zigzagIter.snoc {M : KripkeModel.{w}} {n : ℕ} {w u v : M.World}
    (h₁ : M.zigzagIter n w u) (h₂ : M.zigzag u v) : M.zigzagIter (n + 1) w v :=
  h₁.trans ((zigzagIter_one M u v).mpr h₂)

/-- Symmetry of `n`-step zig-zag reachability `zigzagIter`. -/
theorem zigzagIter.symm {M : KripkeModel.{w}} {n : ℕ} {w v : M.World}
    (h : M.zigzagIter n w v) : M.zigzagIter n v w := by
  induction n generalizing w v with
  | zero => exact Eq.symm h
  | succ n ih =>
    rcases h with ⟨u, hwu, huv⟩
    exact (ih huv).snoc hwu.symm

/-- Connectedness relation `w ⋈ v` on a Kripke model: `w` and `v` are joined by an `n`-step
zig-zag path for some `n : ℕ`. -/
def connected (M : KripkeModel.{w}) (w v : M.World) : Prop := ∃ n : ℕ, M.zigzagIter n w v

/-- Definitional equality for `KripkeModel.connected`. -/
theorem connected_def (M : KripkeModel.{w}) (w v : M.World) :
    M.connected w v = ∃ n : ℕ, M.zigzagIter n w v := rfl

@[simp, grind =] theorem connected_iff (M : KripkeModel.{w}) (w v : M.World) :
    M.connected w v ↔ ∃ n : ℕ, M.zigzagIter n w v := Iff.rfl

/-- Reflexivity of `connected`. -/
theorem connected.refl (M : KripkeModel.{w}) (w : M.World) : M.connected w w := ⟨0, rfl⟩

/-- Symmetry of `connected`. -/
theorem connected.symm {M : KripkeModel.{w}} {w v : M.World} (h : M.connected w v) :
    M.connected v w :=
  let ⟨n, hn⟩ := h; ⟨n, hn.symm⟩

/-- Transitivity of `connected`. -/
theorem connected.trans {M : KripkeModel.{w}} {w u v : M.World}
    (h₁ : M.connected w u) (h₂ : M.connected u v) : M.connected w v :=
  let ⟨m, hm⟩ := h₁; let ⟨n, hn⟩ := h₂; ⟨m + n, hm.trans hn⟩

/-- Comparable worlds `w ≤ v` lie in the same connected component. -/
theorem connected_of_le {M : KripkeModel.{w}} {w v : M.World} (h : w ≤ v) : M.connected w v :=
  ⟨1, (zigzagIter_one M w v).mpr (zigzag_of_le h)⟩

/-- Comparable worlds `v ≤ w` lie in the same connected component. -/
theorem connected_of_ge {M : KripkeModel.{w}} {w v : M.World} (h : v ≤ w) : M.connected w v :=
  ⟨1, (zigzagIter_one M w v).mpr (zigzag_of_ge h)⟩

/-- `M.connected` is an equivalence relation on `M.World`. -/
theorem equivalence_connected (M : KripkeModel.{w}) : Equivalence M.connected where
  refl := connected.refl M
  symm := fun h ↦ h.symm
  trans := fun h₁ h₂ ↦ h₁.trans h₂

/-- Jellyfish lemma: `w` forces `(¬~)^n φ` iff every `n`-step zig-zag neighbor `v` of `w`
forces `φ`. -/
theorem forces_dnIter_iff (M : KripkeModel.{w}) (n : ℕ) (w : M.World) (φ : BiIntFormula) :
    M.forces w (BiIntFormula.dnIter n φ) ↔ ∀ v, M.zigzagIter n w v → M.forces v φ := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [BiIntFormula.dnIter_succ, forces_dn]
    refine ⟨fun h v ⟨u, ⟨z, hwz, huz⟩, huv⟩ ↦ (ih u).mp (h z u hwz huz) v huv, ?_⟩
    intro h z u hwz huz
    exact (ih u).mpr fun v huv ↦ h v ⟨u, ⟨z, hwz, huz⟩, huv⟩

/-! ### n-Bisimulation and Depth-Bounded Invariance -/

/-- Depth-`n` bi-intuitionistic bisimulation `M₁, w₁ ↔ₙ M₂, w₂` matching `(B1)`–`(B5)`. -/
def NBisim (M₁ : KripkeModel.{w}) (M₂ : KripkeModel.{w'}) :
    ℕ → M₁.World → M₂.World → Prop
  | 0, w₁, w₂ => ∀ p : ℕ, w₁ ∈ M₁.val p ↔ w₂ ∈ M₂.val p
  | m + 1, w₁, w₂ =>
      (∀ p : ℕ, w₁ ∈ M₁.val p ↔ w₂ ∈ M₂.val p) ∧
      (∀ v₁ : M₁.World, v₁ ≤ w₁ → ∃ v₂ : M₂.World, v₂ ≤ w₂ ∧ NBisim M₁ M₂ m v₁ v₂) ∧
      (∀ v₁ : M₁.World, w₁ ≤ v₁ → ∃ v₂ : M₂.World, w₂ ≤ v₂ ∧ NBisim M₁ M₂ m v₁ v₂) ∧
      (∀ v₂ : M₂.World, v₂ ≤ w₂ → ∃ v₁ : M₁.World, v₁ ≤ w₁ ∧ NBisim M₁ M₂ m v₁ v₂) ∧
      (∀ v₂ : M₂.World, w₂ ≤ v₂ → ∃ v₁ : M₁.World, w₁ ≤ v₁ ∧ NBisim M₁ M₂ m v₁ v₂)

@[simp, grind =] theorem NBisim_zero (M₁ : KripkeModel.{w}) (M₂ : KripkeModel.{w'})
    (w₁ : M₁.World) (w₂ : M₂.World) :
    M₁.NBisim M₂ 0 w₁ w₂ ↔ ∀ p : ℕ, w₁ ∈ M₁.val p ↔ w₂ ∈ M₂.val p := Iff.rfl

@[simp, grind =] theorem NBisim_succ (M₁ : KripkeModel.{w}) (M₂ : KripkeModel.{w'})
    (m : ℕ) (w₁ : M₁.World) (w₂ : M₂.World) :
    M₁.NBisim M₂ (m + 1) w₁ w₂ ↔
      (∀ p : ℕ, w₁ ∈ M₁.val p ↔ w₂ ∈ M₂.val p) ∧
      (∀ v₁ : M₁.World, v₁ ≤ w₁ → ∃ v₂ : M₂.World, v₂ ≤ w₂ ∧ M₁.NBisim M₂ m v₁ v₂) ∧
      (∀ v₁ : M₁.World, w₁ ≤ v₁ → ∃ v₂ : M₂.World, w₂ ≤ v₂ ∧ M₁.NBisim M₂ m v₁ v₂) ∧
      (∀ v₂ : M₂.World, v₂ ≤ w₂ → ∃ v₁ : M₁.World, v₁ ≤ w₁ ∧ M₁.NBisim M₂ m v₁ v₂) ∧
      (∀ v₂ : M₂.World, w₂ ≤ v₂ → ∃ v₁ : M₁.World, w₁ ≤ v₁ ∧ M₁.NBisim M₂ m v₁ v₂) :=
  Iff.rfl

/-- Reflexivity of `NBisim`. -/
theorem NBisim.refl (M : KripkeModel.{w}) (n : ℕ) (w : M.World) : M.NBisim M n w w := by
  induction n generalizing w with
  | zero => exact fun _ ↦ Iff.rfl
  | succ _ ih =>
    refine ⟨fun _ ↦ Iff.rfl, fun v₁ hv₁ ↦ ⟨v₁, hv₁, ih v₁⟩, fun v₁ hv₁ ↦ ⟨v₁, hv₁, ih v₁⟩,
      fun v₂ hv₂ ↦ ⟨v₂, hv₂, ih v₂⟩, fun v₂ hv₂ ↦ ⟨v₂, hv₂, ih v₂⟩⟩

/-- Symmetry of `NBisim`. -/
theorem NBisim.symm {M₁ : KripkeModel.{w}} {M₂ : KripkeModel.{w'}} {n : ℕ}
    {w₁ : M₁.World} {w₂ : M₂.World} (h : M₁.NBisim M₂ n w₁ w₂) :
    M₂.NBisim M₁ n w₂ w₁ := by
  induction n generalizing w₁ w₂ with
  | zero => exact fun p ↦ (h p).symm
  | succ _ ih =>
    rcases h with ⟨hb1, hb2, hb3, hb4, hb5⟩
    refine ⟨fun p ↦ (hb1 p).symm, ?_, ?_, ?_, ?_⟩
    · intro v₂ hv₂; rcases hb4 v₂ hv₂ with ⟨v₁, hv₁, hsub⟩; exact ⟨v₁, hv₁, ih hsub⟩
    · intro v₂ hv₂; rcases hb5 v₂ hv₂ with ⟨v₁, hv₁, hsub⟩; exact ⟨v₁, hv₁, ih hsub⟩
    · intro v₁ hv₁; rcases hb2 v₁ hv₁ with ⟨v₂, hv₂, hsub⟩; exact ⟨v₂, hv₂, ih hsub⟩
    · intro v₁ hv₁; rcases hb3 v₁ hv₁ with ⟨v₂, hv₂, hsub⟩; exact ⟨v₂, hv₂, ih hsub⟩

/-- Antitonicity of `NBisim` in the depth bound: `m ≤ n` weakens `n`-bisimilarity to
`m`-bisimilarity. -/
theorem NBisim.antitone {M₁ : KripkeModel.{w}} {M₂ : KripkeModel.{w'}} {m n : ℕ}
    (hmn : m ≤ n) {w₁ : M₁.World} {w₂ : M₂.World} (h : M₁.NBisim M₂ n w₁ w₂) :
    M₁.NBisim M₂ m w₁ w₂ := by
  induction m generalizing n w₁ w₂ with
  | zero =>
    cases n with
    | zero => exact h
    | succ _ => exact h.1
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hmn' : m ≤ n := Nat.succ_le_succ_iff.mp hmn
      rcases h with ⟨hb1, hb2, hb3, hb4, hb5⟩
      refine ⟨hb1, ?_, ?_, ?_, ?_⟩
      · intro v₁ hv₁; rcases hb2 v₁ hv₁ with ⟨v₂, hv₂, hsub⟩; exact ⟨v₂, hv₂, ih hmn' hsub⟩
      · intro v₁ hv₁; rcases hb3 v₁ hv₁ with ⟨v₂, hv₂, hsub⟩; exact ⟨v₂, hv₂, ih hmn' hsub⟩
      · intro v₂ hv₂; rcases hb4 v₂ hv₂ with ⟨v₁, hv₁, hsub⟩; exact ⟨v₁, hv₁, ih hmn' hsub⟩
      · intro v₂ hv₂; rcases hb5 v₂ hv₂ with ⟨v₁, hv₁, hsub⟩; exact ⟨v₁, hv₁, ih hmn' hsub⟩

/-- Invariance under `n`-bisimulation: `n`-bisimilar worlds force the same formulas of bi-depth
at most `n`. -/
theorem NBisim.forces_iff {M₁ : KripkeModel.{w}} {M₂ : KripkeModel.{w'}} {n : ℕ}
    {w₁ : M₁.World} {w₂ : M₂.World} {φ : BiIntFormula}
    (h : M₁.NBisim M₂ n w₁ w₂) (hd : φ.biDepth ≤ n) :
    M₁.forces w₁ φ ↔ M₂.forces w₂ φ := by
  induction n generalizing w₁ w₂ φ with
  | zero =>
    have h1 := BiIntFormula.one_le_biDepth φ
    omega
  | succ m ih_n =>
    induction φ using BiIntFormula.induction with
    | var p => exact h.1 p
    | top => simp
    | bot => simp
    | and φ ψ ih₁ ih₂ =>
      simp only [BiIntFormula.biDepth_and, max_le_iff] at hd
      simp only [forces_and]
      exact and_congr (ih₁ hd.1) (ih₂ hd.2)
    | or φ ψ ih₁ ih₂ =>
      simp only [BiIntFormula.biDepth_or, max_le_iff] at hd
      simp only [forces_or]
      exact or_congr (ih₁ hd.1) (ih₂ hd.2)
    | imp φ ψ _ _ =>
      simp only [BiIntFormula.biDepth_imp, Nat.add_le_add_iff_right, max_le_iff] at hd
      simp only [forces_imp]
      refine ⟨fun h1 v₂ hwv₂ hv₂φ ↦ ?_, fun h2 v₁ hwv₁ hv₁φ ↦ ?_⟩
      · rcases h.2.2.2.2 v₂ hwv₂ with ⟨v₁, hwv₁, hbisim⟩
        exact (ih_n hbisim hd.2).mp (h1 v₁ hwv₁ ((ih_n hbisim hd.1).mpr hv₂φ))
      · rcases h.2.2.1 v₁ hwv₁ with ⟨v₂, hwv₂, hbisim⟩
        exact (ih_n hbisim hd.2).mpr (h2 v₂ hwv₂ ((ih_n hbisim hd.1).mp hv₁φ))
    | excl φ ψ _ _ =>
      simp only [BiIntFormula.biDepth_excl, Nat.add_le_add_iff_right, max_le_iff] at hd
      simp only [forces_excl]
      refine ⟨fun ⟨v₁, hv₁w, hv₁φ, hv₁nψ⟩ ↦ ?_, fun ⟨v₂, hv₂w, hv₂φ, hv₂nψ⟩ ↦ ?_⟩
      · rcases h.2.1 v₁ hv₁w with ⟨v₂, hv₂w, hbisim⟩
        exact ⟨v₂, hv₂w, (ih_n hbisim hd.1).mp hv₁φ,
          fun hv₂ψ ↦ hv₁nψ ((ih_n hbisim hd.2).mpr hv₂ψ)⟩
      · rcases h.2.2.2.1 v₂ hv₂w with ⟨v₁, hv₁w, hbisim⟩
        exact ⟨v₁, hv₁w, (ih_n hbisim hd.1).mpr hv₂φ,
          fun hv₁ψ ↦ hv₂nψ ((ih_n hbisim hd.2).mp hv₁ψ)⟩

end KripkeModel

/-! ### Local and Global Semantic Consequence and Soundness -/

/-- Local Kripke semantic consequence `Γ ⊨_l φ` across Kripke models in `Type (w + 1)`. -/
def locConseq (Γ : Set BiIntFormula) (φ : BiIntFormula) : Prop :=
  ∀ (M : KripkeModel.{w}) (w : M.World), (∀ γ ∈ Γ, M.forces w γ) → M.forces w φ

/-- Definitional equality for `locConseq`. -/
theorem locConseq_def (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    locConseq.{w} Γ φ =
      ∀ (M : KripkeModel.{w}) (w : M.World), (∀ γ ∈ Γ, M.forces w γ) → M.forces w φ := rfl

@[simp, grind =] theorem locConseq_iff (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    locConseq.{w} Γ φ ↔
      ∀ (M : KripkeModel.{w}) (w : M.World), (∀ γ ∈ Γ, M.forces w γ) → M.forces w φ :=
  Iff.rfl

/-- Global Kripke semantic consequence `Γ ⊨_g φ` across Kripke models in `Type (w + 1)`. -/
def globConseq (Γ : Set BiIntFormula) (φ : BiIntFormula) : Prop :=
  ∀ (M : KripkeModel.{w}), (∀ w : M.World, ∀ γ ∈ Γ, M.forces w γ) → ∀ w : M.World, M.forces w φ

/-- Definitional equality for `globConseq`. -/
theorem globConseq_def (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    globConseq.{w} Γ φ =
      ∀ (M : KripkeModel.{w}),
        (∀ w : M.World, ∀ γ ∈ Γ, M.forces w γ) → ∀ w : M.World, M.forces w φ := rfl

@[simp, grind =] theorem globConseq_iff (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    globConseq.{w} Γ φ ↔
      ∀ (M : KripkeModel.{w}),
        (∀ w : M.World, ∀ γ ∈ Γ, M.forces w γ) → ∀ w : M.World, M.forces w φ :=
  Iff.rfl

/-- Every bi-intuitionistic Hilbert axiom schema `BiIntAxiom` is forced at every world of every
Kripke model. -/
theorem BiIntAxiom.forces {M : KripkeModel.{w}} {w : M.World} {φ : BiIntFormula}
    (h : BiIntAxiom φ) : M.forces w φ := by
  classical
  cases h with
  | a1 _ _ =>
    simp only [KripkeModel.forces_imp]
    intro v _ hv u hvu _
    exact hv.mono hvu
  | a2 _ _ _ =>
    simp only [KripkeModel.forces_imp]
    intro v₁ _ h1 v₂ hv₁₂ h2 v₃ hv₂₃ hv₃
    exact h1 v₃ (hv₁₂.trans hv₂₃) hv₃ v₃ le_rfl (h2 v₃ hv₂₃ hv₃)
  | a3 _ _ =>
    simp only [KripkeModel.forces_imp, KripkeModel.forces_or]
    intro v _ hv
    exact Or.inl hv
  | a4 _ _ =>
    simp only [KripkeModel.forces_imp, KripkeModel.forces_or]
    intro v _ hv
    exact Or.inr hv
  | a5 _ _ _ =>
    simp only [KripkeModel.forces_imp, KripkeModel.forces_or]
    intro v₁ _ h1 v₂ hv₁₂ h2 v₃ hv₂₃ h3
    exact h3.elim (h1 v₃ (hv₁₂.trans hv₂₃)) (h2 v₃ hv₂₃)
  | a6 _ _ =>
    simp only [KripkeModel.forces_imp, KripkeModel.forces_and]
    intro v _ h
    exact h.1
  | a7 _ _ =>
    simp only [KripkeModel.forces_imp, KripkeModel.forces_and]
    intro v _ h
    exact h.2
  | a8 _ _ _ =>
    simp only [KripkeModel.forces_imp, KripkeModel.forces_and]
    intro v₁ _ h1 v₂ hv₁₂ h2 v₃ hv₂₃ hv₃
    exact ⟨h1 v₃ (hv₁₂.trans hv₂₃) hv₃, h2 v₃ hv₂₃ hv₃⟩
  | a9 _ =>
    simp only [KripkeModel.forces_imp, KripkeModel.forces_bot]
    intro v _ hbot
    exact False.elim hbot
  | a10 _ =>
    simp only [KripkeModel.forces_imp, KripkeModel.forces_top]
    intro v _ _
    trivial
  | a11 φ ψ =>
    simp only [KripkeModel.forces_imp, KripkeModel.forces_or, KripkeModel.forces_excl]
    intro v _ hv
    by_cases hψ : M.forces v ψ
    · exact Or.inl hψ
    · exact Or.inr ⟨v, le_rfl, hv, hψ⟩
  | a12 φ ψ =>
    simp only [KripkeModel.forces_imp, KripkeModel.forces_excl, KripkeModel.forces_wneg]
    rintro v _ ⟨u, huv, huφ, hunψ⟩
    exact ⟨u, huv, fun himp ↦ hunψ (himp u le_rfl huφ)⟩
  | a13 φ ψ χ =>
    simp only [KripkeModel.forces_imp, KripkeModel.forces_excl, KripkeModel.forces_or]
    rintro v _ ⟨u, huv, ⟨z, hzu, hzφ, hznψ⟩, hunχ⟩
    exact ⟨z, hzu.trans huv, hzφ, fun hzor ↦ hzor.elim hznψ fun hzχ ↦ hunχ (hzχ.mono hzu)⟩
  | a14 φ ψ =>
    simp only [KripkeModel.forces_imp, KripkeModel.forces_neg, KripkeModel.forces_excl]
    intro v₁ _ h1 v₂ hv₁₂ hv₂φ
    by_contra hv₂nψ
    exact h1 v₂ hv₁₂ ⟨v₂, le_rfl, hv₂φ, hv₂nψ⟩

/-- Soundness of `wBIHPrv` with respect to local Kripke consequence `locConseq`. -/
theorem wBIHPrv.locConseq {Γ : Set BiIntFormula} {φ : BiIntFormula}
    (h : wBIHPrv Γ φ) : locConseq.{w} Γ φ := by
  intro M w hΓ
  induction h generalizing w with
  | ax hax => exact hax.forces
  | el hel => exact hΓ _ hel
  | mp _ _ ih₁ ih₂ => exact (ih₂ w hΓ) w le_rfl (ih₁ w hΓ)
  | wDN _ ih =>
    rw [KripkeModel.forces_dn]
    intro v u _ _
    exact ih u fun _ hmem ↦ False.elim hmem

/-- Soundness of `sBIHPrv` with respect to global Kripke consequence `globConseq`. -/
theorem sBIHPrv.globConseq {Γ : Set BiIntFormula} {φ : BiIntFormula}
    (h : sBIHPrv Γ φ) : globConseq.{w} Γ φ := by
  intro M hΓ w
  induction h generalizing w with
  | ax hax => exact hax.forces
  | el hel => exact hΓ w _ hel
  | mp _ _ ih₁ ih₂ => exact (ih₂ w) w le_rfl (ih₁ w)
  | sDN _ ih =>
    rw [KripkeModel.forces_dn]
    intro v u _ _
    exact ih u

/-! ### Finite Disjunctions, Prime wBIH-Theories, and Canonical Completeness -/

/-- Finite disjunction `⋁ l` of a list of formulas (`[]` maps to `⊥`). -/
def disjList : List BiIntFormula → BiIntFormula
  | [] => BiIntFormula.bot
  | φ :: l => φ.or (disjList l)

@[simp, grind =] theorem disjList_nil : disjList [] = BiIntFormula.bot := rfl

@[simp, grind =] theorem disjList_cons (φ : BiIntFormula) (l : List BiIntFormula) :
    disjList (φ :: l) = φ.or (disjList l) := rfl

@[simp, grind =] theorem KripkeModel.forces_disjList (M : KripkeModel.{w}) (w : M.World)
    (l : List BiIntFormula) :
    M.forces w (disjList l) ↔ ∃ ψ ∈ l, M.forces w ψ := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

private lemma wBIHPrv_or_intro_disjList {Γ : Set BiIntFormula} {φ : BiIntFormula}
    {l : List BiIntFormula} (h : φ ∈ l) : wBIHPrv Γ (φ.imp (disjList l)) := by
  induction l with
  | nil => simp at h
  | cons ψ l ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · exact .ax (.a3 φ (disjList l))
    · exact wBIHPrv.imp_trans (ih hmem) (.ax (.a4 ψ (disjList l)))

private lemma wBIHPrv_disjList_mono {Γ : Set BiIntFormula} {l₁ l₂ : List BiIntFormula}
    (hsub : ∀ φ ∈ l₁, φ ∈ l₂) : wBIHPrv Γ ((disjList l₁).imp (disjList l₂)) := by
  induction l₁ with
  | nil => exact .ax (.a9 (disjList l₂))
  | cons φ l₁ ih =>
    exact wBIHPrv.deduction <| wBIHPrv.or_elim (.el (Set.mem_insert _ _))
      (wBIHPrv_or_intro_disjList (hsub φ (.head _)))
      ((ih fun ψ hψ ↦ hsub ψ (.tail _ hψ)).mono (Set.subset_insert _ _))

private lemma wBIHPrv_disjList_const_imp {Γ : Set BiIntFormula} {l : List BiIntFormula}
    {ψ : BiIntFormula} (h : ∀ χ ∈ l, χ = ψ) : wBIHPrv Γ ((disjList l).imp ψ) := by
  induction l with
  | nil => exact .ax (.a9 ψ)
  | cons χ l ih =>
    rcases h χ (.head _) with rfl
    exact wBIHPrv.deduction <| wBIHPrv.or_elim (.el (Set.mem_insert _ _))
      (wBIHPrv.imp_refl _ χ)
      ((ih fun θ hθ ↦ h θ (.tail _ hθ)).mono (Set.subset_insert _ _))

private lemma wBIHPrv_exists_filter_disjList_imp (Γ : Set BiIntFormula)
    (L : List BiIntFormula) (ψ : BiIntFormula) :
    ∃ L' : List BiIntFormula,
      (∀ χ ∈ L', χ ∈ L ∧ χ ≠ ψ) ∧ wBIHPrv Γ ((disjList L).imp (ψ.or (disjList L'))) := by
  classical
  induction L with
  | nil => exact ⟨[], fun _ hmem ↦ by simp at hmem, .ax (.a9 _)⟩
  | cons χ L₀ ih =>
    rcases ih with ⟨L'₀, hL'₀, hprv⟩
    by_cases hχψ : χ = ψ
    · subst hχψ
      refine ⟨L'₀, fun θ hθ ↦ ⟨.tail _ (hL'₀ θ hθ).1, (hL'₀ θ hθ).2⟩, ?_⟩
      exact wBIHPrv.deduction <| wBIHPrv.or_elim (.el (Set.mem_insert _ _))
        (.ax (.a3 χ (disjList L'₀)))
        (hprv.mono (Set.subset_insert _ _))
    · refine ⟨χ :: L'₀, fun θ hθ ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hθ with rfl | hmem
        · exact ⟨.head _, hχψ⟩
        · exact ⟨.tail _ (hL'₀ θ hmem).1, (hL'₀ θ hmem).2⟩
      · have hright : wBIHPrv Γ ((ψ.or (disjList L'₀)).imp (ψ.or (disjList (χ :: L'₀)))) :=
          wBIHPrv.deduction <| wBIHPrv.or_elim (.el (Set.mem_insert _ _))
            (.ax (.a3 ψ _))
            (wBIHPrv.imp_trans (.ax (.a4 χ (disjList L'₀))) (.ax (.a4 ψ _)))
        exact wBIHPrv.deduction <| wBIHPrv.or_elim (.el (Set.mem_insert _ _))
          (wBIHPrv.imp_trans (.ax (.a3 χ (disjList L'₀))) (.ax (.a4 ψ _)))
          ((wBIHPrv.imp_trans hprv hright).mono (Set.subset_insert _ _))

/-- A prime `wBIH`-theory: a consistent, `wBIHPrv`-closed set of formulas with the disjunction
property. -/
@[ext]
structure PrimeWTheory : Type where
  /-- Underlying set of formulas. -/
  carrier : Set BiIntFormula
  /-- Deductive closure under `wBIHPrv`. -/
  ded_closed : ∀ {φ : BiIntFormula}, wBIHPrv carrier φ → φ ∈ carrier
  /-- Consistency: `⊥` is not in `carrier`. -/
  bot_notMem : BiIntFormula.bot ∉ carrier
  /-- Primeness: `φ ∨ ψ ∈ carrier` implies `φ ∈ carrier ∨ ψ ∈ carrier`. -/
  or_mem : ∀ {φ ψ : BiIntFormula}, φ.or ψ ∈ carrier → φ ∈ carrier ∨ ψ ∈ carrier

namespace PrimeWTheory

/-- Inclusion preorder on `PrimeWTheory`. -/
instance instPreorderPrimeWTheory : Preorder PrimeWTheory where
  le P Q := P.carrier ⊆ Q.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂

@[simp, grind =] theorem le_iff {P Q : PrimeWTheory} : P ≤ Q ↔ P.carrier ⊆ Q.carrier := Iff.rfl

@[simp, grind =] theorem wBIHPrv_iff {P : PrimeWTheory} {φ : BiIntFormula} :
    wBIHPrv P.carrier φ ↔ φ ∈ P.carrier :=
  ⟨P.ded_closed, .el⟩

@[simp] theorem top_mem (P : PrimeWTheory) : BiIntFormula.top ∈ P.carrier :=
  P.ded_closed (wBIHPrv.top _)

@[simp, grind =] theorem and_mem_iff {P : PrimeWTheory} {φ ψ : BiIntFormula} :
    φ.and ψ ∈ P.carrier ↔ φ ∈ P.carrier ∧ ψ ∈ P.carrier :=
  ⟨fun h ↦ ⟨P.ded_closed (wBIHPrv.and_elim_left (.el h)),
    P.ded_closed (wBIHPrv.and_elim_right (.el h))⟩,
   fun ⟨hφ, hψ⟩ ↦ P.ded_closed (wBIHPrv.and_intro (.el hφ) (.el hψ))⟩

@[simp, grind =] theorem or_mem_iff {P : PrimeWTheory} {φ ψ : BiIntFormula} :
    φ.or ψ ∈ P.carrier ↔ φ ∈ P.carrier ∨ ψ ∈ P.carrier :=
  ⟨P.or_mem, fun h ↦ h.elim
    (fun hφ ↦ P.ded_closed (wBIHPrv.or_intro_left (.el hφ)))
    (fun hψ ↦ P.ded_closed (wBIHPrv.or_intro_right (.el hψ)))⟩

@[simp, grind =] theorem disjList_mem_iff {P : PrimeWTheory} {l : List BiIntFormula} :
    disjList l ∈ P.carrier ↔ ∃ φ ∈ l, φ ∈ P.carrier := by
  induction l with
  | nil => simp [P.bot_notMem]
  | cons φ l ih => simp [ih]

end PrimeWTheory

/-- Pair consistency `WPairConsistent Γ Δ`: no finite disjunction from `Δ` is derivable from
`Γ` in `wBIHPrv`. -/
def WPairConsistent (Γ Δ : Set BiIntFormula) : Prop :=
  ∀ L : List BiIntFormula, (∀ ψ ∈ L, ψ ∈ Δ) → ¬ wBIHPrv Γ (disjList L)

/-- Definitional equality for `WPairConsistent`. -/
theorem wPairConsistent_def (Γ Δ : Set BiIntFormula) :
    WPairConsistent Γ Δ =
      ∀ L : List BiIntFormula, (∀ ψ ∈ L, ψ ∈ Δ) → ¬ wBIHPrv Γ (disjList L) := rfl

@[simp, grind =] theorem wPairConsistent_iff (Γ Δ : Set BiIntFormula) :
    WPairConsistent Γ Δ ↔
      ∀ L : List BiIntFormula, (∀ ψ ∈ L, ψ ∈ Δ) → ¬ wBIHPrv Γ (disjList L) := Iff.rfl

private lemma finset_subset_mem_chain {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) {T₀ : Set α} (hT₀ : T₀ ∈ c) (F : Finset α)
    (hF : (F : Set α) ⊆ ⋃₀ c) : ∃ T ∈ c, (F : Set α) ⊆ T := by
  classical
  induction F using Finset.induction with
  | empty => exact ⟨T₀, hT₀, by simp⟩
  | insert x F' _ ih =>
    have hxU : x ∈ ⋃₀ c := hF (by simp)
    rcases hxU with ⟨T₁, hT₁, hxT₁⟩
    rcases ih ((by simp : (F' : Set α) ⊆ ↑(insert x F')).trans hF) with ⟨T₂, hT₂, hF'T₂⟩
    rcases hc.total hT₁ hT₂ with h12 | h21
    · exact ⟨T₂, hT₂, by
        intro y hy
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
        · exact h12 hxT₁
        · exact hF'T₂ hy'⟩
    · exact ⟨T₁, hT₁, by
        intro y hy
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
        · exact hxT₁
        · exact h21 (hF'T₂ hy')⟩

/-- Pair-extension (Lindenbaum) lemma for `wBIH`: any `wBIH`-separable pair `(Γ, Δ)` extends
to a prime `wBIH`-theory `P ⊇ Γ` disjoint from `Δ`. -/
theorem exists_primeWTheory_separating {Γ Δ : Set BiIntFormula}
    (hpair : WPairConsistent Γ Δ) :
    ∃ P : PrimeWTheory, Γ ⊆ P.carrier ∧ Disjoint P.carrier Δ := by
  let S : Set (Set BiIntFormula) := {T | Γ ⊆ T ∧ WPairConsistent T Δ}
  have hΓS : Γ ∈ S := ⟨Set.Subset.rfl, hpair⟩
  obtain ⟨P, hΓP, hmax⟩ := zorn_subset_nonempty S (fun c hcS hc ⟨T₀, hT₀⟩ ↦ by
    refine ⟨⋃₀ c, ⟨(hcS hT₀).1.trans (Set.subset_sUnion_of_mem hT₀), ?_⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
    intro L hL hprv
    obtain ⟨F, hFU, hFprv⟩ := hprv.isFinitary
    obtain ⟨T, hTc, hFT⟩ := finset_subset_mem_chain hc hT₀ F hFU
    exact (hcS hTc).2 L hL (hFprv.mono hFT)) Γ hΓS
  have hPS : P ∈ S := hmax.prop
  have hded : ∀ {φ : BiIntFormula}, wBIHPrv P φ → φ ∈ P := fun {φ} hprv ↦ by
    have hins : insert φ P ∈ S := by
      refine ⟨hΓP.trans (Set.subset_insert _ _), fun L hL hLprv ↦ hPS.2 L hL ?_⟩
      exact hLprv.cut fun ψ hψ ↦ hψ.elim (fun heq ↦ heq ▸ hprv) (fun hP ↦ .el hP)
    exact (hmax.eq_of_subset hins (Set.subset_insert φ P)) ▸ Set.mem_insert φ P
  have hbot : BiIntFormula.bot ∉ P := fun hmem ↦
    hPS.2 [] (fun _ hm ↦ by simp at hm) (.el hmem)
  have hor : ∀ {φ ψ : BiIntFormula}, φ.or ψ ∈ P → φ ∈ P ∨ ψ ∈ P := fun {φ ψ} hor ↦ by
    classical
    by_contra hnot
    rw [not_or] at hnot
    have hnot_mem (χ : BiIntFormula) (hχ : χ ∉ P) :
        ∃ L : List BiIntFormula, (∀ θ ∈ L, θ ∈ Δ) ∧ wBIHPrv (insert χ P) (disjList L) := by
      by_contra hcons
      push Not at hcons
      have hins : insert χ P ∈ S := ⟨hΓP.trans (Set.subset_insert _ _), hcons⟩
      exact hχ ((hmax.eq_of_subset hins (Set.subset_insert χ P)) ▸ Set.mem_insert χ P)
    obtain ⟨L₁, hL₁, hprv₁⟩ := hnot_mem φ hnot.1
    obtain ⟨L₂, hL₂, hprv₂⟩ := hnot_mem ψ hnot.2
    have h1 : wBIHPrv P (φ.imp (disjList (L₁ ++ L₂))) :=
      wBIHPrv.imp_trans (wBIHPrv.deduction hprv₁)
        (wBIHPrv_disjList_mono fun θ hθ ↦ List.mem_append_left L₂ hθ)
    have h2 : wBIHPrv P (ψ.imp (disjList (L₁ ++ L₂))) :=
      wBIHPrv.imp_trans (wBIHPrv.deduction hprv₂)
        (wBIHPrv_disjList_mono fun θ hθ ↦ List.mem_append_right L₁ hθ)
    refine hPS.2 (L₁ ++ L₂) (fun θ hθ ↦ ?_) (wBIHPrv.or_elim (.el hor) h1 h2)
    rcases List.mem_append.mp hθ with hmem₁ | hmem₂
    · exact hL₁ θ hmem₁
    · exact hL₂ θ hmem₂
  refine ⟨⟨P, hded, hbot, hor⟩, hΓP, Set.disjoint_left.mpr fun ψ hψP hψΔ ↦ ?_⟩
  exact hPS.2 [ψ] (fun θ hθ ↦ by rcases List.mem_singleton.mp hθ with rfl; exact hψΔ)
    (wBIHPrv.or_intro_left (.el hψP))

/-- Canonical Kripke model `canonicalWModel.{w}` for `wBIH`, whose worlds are `ULift.{w}`
copies of prime `wBIH`-theories ordered by inclusion. -/
def canonicalWModel : KripkeModel.{w} :=
  KripkeModel.mkOfMono (World := ULift.{w} PrimeWTheory)
    (fun p ↦ {P : ULift.{w} PrimeWTheory | BiIntFormula.var p ∈ P.down.carrier})
    (fun _ _ _ hle hmem ↦ (PrimeWTheory.le_iff.mp hle) hmem)

/-- Definitional equality for `canonicalWModel`. -/
theorem canonicalWModel_def :
    canonicalWModel.{w} =
      KripkeModel.mkOfMono (World := ULift.{w} PrimeWTheory)
        (fun p ↦ {P : ULift.{w} PrimeWTheory | BiIntFormula.var p ∈ P.down.carrier})
        (fun _ _ _ hle hmem ↦ (PrimeWTheory.le_iff.mp hle) hmem) := rfl

@[simp, grind =] theorem mem_canonicalWModel_val (p : ℕ) (P : canonicalWModel.{w}.World) :
    P ∈ canonicalWModel.{w}.val p ↔ BiIntFormula.var p ∈ P.down.carrier := Iff.rfl

/-- Truth lemma for `canonicalWModel`: a prime theory `P` forces `φ` iff `φ ∈ P`. -/
theorem canonicalWModel_forces_iff (P : canonicalWModel.{w}.World) (φ : BiIntFormula) :
    canonicalWModel.{w}.forces P φ ↔ φ ∈ P.down.carrier := by
  induction φ using BiIntFormula.induction generalizing P with
  | var p => rfl
  | top => simp
  | bot => simp [P.down.bot_notMem]
  | and φ ψ ih₁ ih₂ => simp [ih₁ P, ih₂ P]
  | or φ ψ ih₁ ih₂ => simp [ih₁ P, ih₂ P]
  | imp φ ψ ih₁ ih₂ =>
    simp only [KripkeModel.forces_imp]
    refine ⟨fun h ↦ ?_, fun himp Q hPQ hQφ ↦ ?_⟩
    · classical
      by_contra hnot
      have hpair : WPairConsistent (insert φ P.down.carrier) {ψ} := by
        intro L hL hprv
        have hψprv : wBIHPrv (insert φ P.down.carrier) ψ :=
          .mp hprv (wBIHPrv_disjList_const_imp fun θ hθ ↦ Set.mem_singleton_iff.mp (hL θ hθ))
        exact hnot (P.down.ded_closed (wBIHPrv.deduction hψprv))
      obtain ⟨Q, hsub, hdisj⟩ := exists_primeWTheory_separating hpair
      have hPQ : P ≤ ⟨Q⟩ := (Set.subset_insert φ P.down.carrier).trans hsub
      have hQφ : canonicalWModel.{w}.forces ⟨Q⟩ φ :=
        (ih₁ ⟨Q⟩).mpr (hsub (Set.mem_insert φ P.down.carrier))
      have hQψ : ψ ∈ Q.carrier := (ih₂ ⟨Q⟩).mp (h ⟨Q⟩ hPQ hQφ)
      exact Set.disjoint_left.mp hdisj hQψ (Set.mem_singleton ψ)
    · exact (ih₂ Q).mpr (Q.down.ded_closed (.mp (.el ((ih₁ Q).mp hQφ)) (.el (hPQ himp))))
  | excl φ ψ ih₁ ih₂ =>
    simp only [KripkeModel.forces_excl]
    refine ⟨fun ⟨Q, hQP, hQφ, hQnψ⟩ ↦ ?_, fun hexcl ↦ ?_⟩
    · have hφQ : φ ∈ Q.down.carrier := (ih₁ Q).mp hQφ
      have hor : ψ.or (φ.excl ψ) ∈ Q.down.carrier :=
        Q.down.ded_closed (.mp (.el hφQ) (.ax (.a11 φ ψ)))
      rcases Q.down.or_mem hor with hψQ | hexclQ
      · exact False.elim (hQnψ ((ih₂ Q).mpr hψQ))
      · exact hQP hexclQ
    · have hpair : WPairConsistent {φ} (insert ψ (P.down.carrier)ᶜ) := by
        intro L hL hprv
        obtain ⟨L', hL', hLimp⟩ := wBIHPrv_exists_filter_disjList_imp ∅ L ψ
        have hprv_empty : wBIHPrv ∅ (φ.imp (ψ.or (disjList L'))) :=
          wBIHPrv.imp_trans (wBIHPrv.deduction (by simpa using hprv)) hLimp
        have hexcl_imp : wBIHPrv ∅ ((φ.excl ψ).imp (disjList L')) :=
          (wBIHPrv_empty_excl_imp_iff φ ψ (disjList L')).mpr hprv_empty
        have hPdisj : disjList L' ∈ P.down.carrier :=
          P.down.ded_closed (.mp (.el hexcl) (hexcl_imp.mono (Set.empty_subset _)))
        rcases (PrimeWTheory.disjList_mem_iff.mp hPdisj) with ⟨χ, hχL', hχP⟩
        have hmem := hL χ (hL' χ hχL').1
        rcases Set.mem_insert_iff.mp hmem with rfl | hcompl
        · exact (hL' χ hχL').2 rfl
        · exact hcompl hχP
      obtain ⟨Q, hsub, hdisj⟩ := exists_primeWTheory_separating hpair
      have hQP : ⟨Q⟩ ≤ P := by
        change Q.carrier ⊆ P.down.carrier
        intro χ hχQ
        by_contra hχnP
        exact Set.disjoint_left.mp hdisj hχQ (Set.mem_insert_of_mem ψ hχnP)
      have hQφ : canonicalWModel.{w}.forces ⟨Q⟩ φ :=
        (ih₁ ⟨Q⟩).mpr (hsub (Set.mem_singleton φ))
      have hQnψ : ¬ canonicalWModel.{w}.forces ⟨Q⟩ ψ := fun hψ ↦
        Set.disjoint_left.mp hdisj ((ih₂ ⟨Q⟩).mp hψ) (Set.mem_insert ψ _)
      exact ⟨⟨Q⟩, hQP, hQφ, hQnψ⟩

/-- Soundness and completeness of `wBIHPrv` with respect to local Kripke consequence. -/
theorem wBIHPrv_iff_locConseq {Γ : Set BiIntFormula} {φ : BiIntFormula} :
    wBIHPrv Γ φ ↔ locConseq.{w} Γ φ := by
  refine ⟨wBIHPrv.locConseq, fun hloc ↦ ?_⟩
  by_contra hnot
  have hpair : WPairConsistent Γ {φ} := by
    intro L hL hprv
    exact hnot (.mp hprv (wBIHPrv_disjList_const_imp fun θ hθ ↦ Set.mem_singleton_iff.mp (hL θ hθ)))
  obtain ⟨P, hΓP, hdisj⟩ := exists_primeWTheory_separating hpair
  have hPΓ : ∀ γ ∈ Γ, canonicalWModel.{w}.forces ⟨P⟩ γ := fun γ hγ ↦
    (canonicalWModel_forces_iff ⟨P⟩ γ).mpr (hΓP hγ)
  have hPφ : φ ∈ P.carrier :=
    (canonicalWModel_forces_iff ⟨P⟩ φ).mp (hloc canonicalWModel.{w} ⟨P⟩ hPΓ)
  exact Set.disjoint_left.mp hdisj hPφ (Set.mem_singleton φ)

/-- Restriction of a Kripke model `M` to the zig-zag connected component of a world `w₀`. -/
def KripkeModel.connectedComponent (M : KripkeModel.{w}) (w₀ : M.World) : KripkeModel.{w} :=
  KripkeModel.mkOfMono (World := {v : M.World // M.connected w₀ v})
    (fun p ↦ {v : {v : M.World // M.connected w₀ v} | v.1 ∈ M.val p})
    (fun p _ _ hle hmem ↦ (M.val p).upper hle hmem)

/-- Definitional equality for `KripkeModel.connectedComponent`. -/
theorem KripkeModel.connectedComponent_def (M : KripkeModel.{w}) (w₀ : M.World) :
    M.connectedComponent w₀ =
      KripkeModel.mkOfMono (World := {v : M.World // M.connected w₀ v})
        (fun p ↦ {v : {v : M.World // M.connected w₀ v} | v.1 ∈ M.val p})
        (fun p _ _ hle hmem ↦ (M.val p).upper hle hmem) := rfl

@[simp, grind =] theorem KripkeModel.mem_connectedComponent_val (M : KripkeModel.{w})
    (w₀ : M.World) (p : ℕ) (v : (M.connectedComponent w₀).World) :
    v ∈ (M.connectedComponent w₀).val p ↔ v.1 ∈ M.val p := Iff.rfl

/-- Forcing on `M.connectedComponent w₀` coincides with forcing in `M`. -/
theorem KripkeModel.forces_connectedComponent_iff (M : KripkeModel.{w}) (w₀ : M.World)
    (v : (M.connectedComponent w₀).World) (φ : BiIntFormula) :
    (M.connectedComponent w₀).forces v φ ↔ M.forces v.1 φ := by
  induction φ using BiIntFormula.induction generalizing v with
  | var p => rfl
  | top => simp
  | bot => simp
  | and φ ψ ih₁ ih₂ => simp [ih₁ v, ih₂ v]
  | or φ ψ ih₁ ih₂ => simp [ih₁ v, ih₂ v]
  | imp φ ψ ih₁ ih₂ =>
    simp only [KripkeModel.forces_imp]
    refine ⟨fun h u hvu huφ ↦ ?_, fun h u hvu huφ ↦ ?_⟩
    · have hu_conn : M.connected w₀ u := v.2.trans (KripkeModel.connected_of_le hvu)
      exact (ih₂ ⟨u, hu_conn⟩).mp (h ⟨u, hu_conn⟩ hvu ((ih₁ ⟨u, hu_conn⟩).mpr huφ))
    · exact (ih₂ u).mpr (h u.1 hvu ((ih₁ u).mp huφ))
  | excl φ ψ ih₁ ih₂ =>
    simp only [KripkeModel.forces_excl]
    refine ⟨fun ⟨u, huv, huφ, hunψ⟩ ↦ ?_, fun ⟨u, huv, huφ, hunψ⟩ ↦ ?_⟩
    · exact ⟨u.1, huv, (ih₁ u).mp huφ, fun hψ ↦ hunψ ((ih₂ u).mpr hψ)⟩
    · have hu_conn : M.connected w₀ u := v.2.trans (KripkeModel.connected_of_ge huv)
      exact ⟨⟨u, hu_conn⟩, huv, (ih₁ ⟨u, hu_conn⟩).mpr huφ,
        fun hψ ↦ hunψ ((ih₂ ⟨u, hu_conn⟩).mp hψ)⟩

private lemma sBIHPrv_of_wBIHPrv_subset {Γ Δ : Set BiIntFormula} {ψ : BiIntFormula}
    (h : wBIHPrv Δ ψ) (hsub : Δ ⊆ {χ | sBIHPrv Γ χ}) : sBIHPrv Γ ψ := by
  induction h with
  | ax hax => exact .ax hax
  | el hel => exact hsub hel
  | mp _ _ ih₁ ih₂ => exact .mp (ih₁ hsub) (ih₂ hsub)
  | wDN hw => exact .sDN (hw.to_sBIHPrv.mono (Set.empty_subset Γ))

/-- Soundness and completeness of `sBIHPrv` with respect to global Kripke consequence. -/
theorem sBIHPrv_iff_globConseq {Γ : Set BiIntFormula} {φ : BiIntFormula} :
    sBIHPrv Γ φ ↔ globConseq.{w} Γ φ := by
  refine ⟨sBIHPrv.globConseq, fun hglob ↦ ?_⟩
  by_contra hnot
  let S : Set BiIntFormula := {χ | sBIHPrv Γ χ}
  have hnot_w : ¬ wBIHPrv S φ := fun hprv ↦
    hnot (sBIHPrv_of_wBIHPrv_subset hprv Set.Subset.rfl)
  have hpair : WPairConsistent S {φ} := by
    intro L hL hprv
    exact hnot_w
      (.mp hprv (wBIHPrv_disjList_const_imp fun θ hθ ↦ Set.mem_singleton_iff.mp (hL θ hθ)))
  obtain ⟨P₀, hSP₀, hdisj⟩ := exists_primeWTheory_separating hpair
  let M := canonicalWModel.{w}.connectedComponent ⟨P₀⟩
  have hMΓ : ∀ w : M.World, ∀ γ ∈ Γ, M.forces w γ := fun w γ hγ ↦ by
    obtain ⟨n, hn⟩ := w.2
    have hdn : BiIntFormula.dnIter n γ ∈ P₀.carrier :=
      hSP₀ (sBIHPrv.dnIter n (.el hγ))
    have hP₀dn : canonicalWModel.{w}.forces ⟨P₀⟩ (BiIntFormula.dnIter n γ) :=
      (canonicalWModel_forces_iff ⟨P₀⟩ (BiIntFormula.dnIter n γ)).mpr hdn
    have hQγ : canonicalWModel.{w}.forces w.1 γ :=
      (canonicalWModel.{w}.forces_dnIter_iff n ⟨P₀⟩ γ).mp hP₀dn w.1 hn
    exact (canonicalWModel.{w}.forces_connectedComponent_iff ⟨P₀⟩ w γ).mpr hQγ
  let w₀ : M.World := ⟨⟨P₀⟩, KripkeModel.connected.refl canonicalWModel.{w} ⟨P₀⟩⟩
  have hMφ : M.forces w₀ φ := hglob M hMΓ w₀
  have hP₀φ : φ ∈ P₀.carrier :=
    (canonicalWModel_forces_iff ⟨P₀⟩ φ).mp
      ((canonicalWModel.{w}.forces_connectedComponent_iff ⟨P₀⟩ w₀ φ).mp hMφ)
  exact Set.disjoint_left.mp hdisj hP₀φ (Set.mem_singleton φ)

end Papers.arxiv_2503_17159
