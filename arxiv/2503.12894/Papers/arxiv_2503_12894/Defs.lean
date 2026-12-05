module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, Eitan
   Yaakobi, "Function-Correcting Codes for b-Symbol Read Channels", arXiv:2503.12894 (v1),
   https://arxiv.org/abs/2503.12894. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12894.Basic
public import PaperLib.InformationTheory.Coding.FunctionCorrecting
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# Function-Correcting $b$-Symbol Codes and Distance Matrices (`arXiv:2503.12894v1`, Section 3)

This module defines the core Section 3 objects from Anamika Singh, Abhay Kumar Singh, and Eitan
Yaakobi, *"Function-Correcting Codes for $b$-Symbol Read Channels"* (`arXiv:2503.12894v1`), inside
`namespace Papers.«arxiv-2503.12894»`, on top of `TauCeti.IsSystematicEncoder`,
`TauCeti.mkSystematicEncoder`, `TauCeti.redundancyPart`, `TauCeti.bSymbolDist`, and
`SimpleGraph`:

## Main declarations

* `IsBSymbolFCC`: systematic encoder `enc : (Fin k → F) → (Fin (k + r) → F)` satisfying
  `2 * t + 1 ≤ bSymbolDist b (enc x₁) (enc x₂)` whenever `f x₁ ≠ f x₂` (Sec. 3, Def. 3.1).
* `optimalBSymbolFCCRedundancy`: optimal redundancy $r_b^f(k, t)$ (Sec. 3, Def. 3.2), together with
  attainment (`exists_isBSymbolFCC_optimalBSymbolFCCRedundancy`) and minimality API.
* `functionDepGraph` and `gammaBSymbolFCC`: function-dependent graph $G_f^b(k, t, r)$ on
  `(Fin k → F) × (Fin r → F)` and minimum `r` admitting an independent set of size
  `(Fintype.card F) ^ k`, along with `gammaBSymbolFCC_eq_optimalBSymbolFCCRedundancy`
  (`r_b^f(k, t) = γ_f^b(k, t)`, Sec. 3.1).
* `bSymbolDistMatrix₁`, `bSymbolDistMatrix₂`, `fullBSymbolDistMatrix₁`,
  `fullBSymbolDistMatrix₁_apply`, `fullBSymbolDistMatrix₂`, `fullBSymbolDistMatrix₂_apply`:
  irregular $b$-symbol distance matrices $\mathbf{B}_f^{(1)}(t, x_0, \dots, x_{M-1})$ and
  $\mathbf{B}_f^{(2)}(t, x_0, \dots, x_{M-1})$ (Sec. 3.2, Def. 3.4).
* `funcValBSymbolDist` and `funcBSymbolDistMatrix₁`, `funcBSymbolDistMatrix₂`:
  minimum $b$-symbol distance $d_b^f(f_1, f_2)$ between fibers and the order-$E$ matrices
  $\mathbf{B}_f^{(1)}(t, f_1, \dots, f_E)$ and $\mathbf{B}_f^{(2)}(t, f_1, \dots, f_E)$ (Sec. 3.3).
-/

public section

namespace Papers.arxiv_2503_12894

open Finset

/-! ### 1. Function-Correcting $b$-Symbol Codes & Optimal Redundancy (Section 3, Defs. 3.1–3.2) -/

section CoreDefs

/-- **Section 3, Definition 3.1**: A systematic encoding map `enc : (Fin k → F) → (Fin (k + r) → F)`
is a function-correcting $b$-symbol code (FCBC) for `f : (Fin k → F) → Y` correcting `t`
$b$-symbol errors iff `enc` is systematic (`TauCeti.IsSystematicEncoder enc`) and
`2 * t + 1 ≤ bSymbolDist b (enc x₁) (enc x₂)` whenever `f x₁ ≠ f x₂`. -/
def IsBSymbolFCC {F Y : Type*} [DecidableEq F] {k r : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (enc : (Fin k → F) → (Fin (k + r) → F)) : Prop :=
  TauCeti.IsSystematicEncoder enc ∧
    ∀ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂ → 2 * t + 1 ≤ TauCeti.bSymbolDist b (enc x₁) (enc x₂)

theorem isBSymbolFCC_def {F Y : Type*} [DecidableEq F] {k r : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (enc : (Fin k → F) → (Fin (k + r) → F)) :
    IsBSymbolFCC f b t enc =
      (TauCeti.IsSystematicEncoder enc ∧
        ∀ x₁ x₂ : Fin k → F,
          f x₁ ≠ f x₂ → 2 * t + 1 ≤ TauCeti.bSymbolDist b (enc x₁) (enc x₂)) := by
  simp [IsBSymbolFCC]

@[simp, grind =]
theorem isBSymbolFCC_iff {F Y : Type*} [DecidableEq F] {k r : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (enc : (Fin k → F) → (Fin (k + r) → F)) :
    IsBSymbolFCC f b t enc ↔
      TauCeti.IsSystematicEncoder enc ∧
        ∀ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂ → 2 * t + 1 ≤ TauCeti.bSymbolDist b (enc x₁) (enc x₂) :=
  Iff.rfl

/-- Every systematic encoder `enc` is of the form `mkSystematicEncoder (redundancyPart enc)`. -/
theorem eq_mkSystematicEncoder_of_isSystematicEncoder {F : Type*} {k r : ℕ}
    {enc : (Fin k → F) → (Fin (k + r) → F)} (henc : TauCeti.IsSystematicEncoder enc)
    (x : Fin k → F) :
    enc x = TauCeti.mkSystematicEncoder (TauCeti.redundancyPart enc) x := by
  ext i
  induction i using Fin.addCases with
  | left j =>
    rw [TauCeti.mkSystematicEncoder_castAdd, henc.apply_castAdd]
  | right j =>
    rw [TauCeti.mkSystematicEncoder_natAdd, TauCeti.redundancyPart_apply]

theorem exists_isBSymbolFCC {F Y : Type*} [DecidableEq F]
    {k : ℕ} (f : (Fin k → F) → Y) {b : ℕ} (hb : 1 ≤ b) (t : ℕ) :
    ∃ (r : ℕ) (enc : (Fin k → F) → (Fin (k + r) → F)), IsBSymbolFCC f b t enc := by
  classical
  let r' := (2 * t + 1) * k
  let red : (Fin k → F) → (Fin r' → F) := fun x u ↦
    x ⟨u.1 / (2 * t + 1), Nat.div_lt_of_lt_mul u.2⟩
  let enc := TauCeti.mkSystematicEncoder red
  refine ⟨r', enc, TauCeti.isSystematicEncoder_mkSystematicEncoder red, fun x₁ x₂ hne ↦ ?_⟩
  have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg f h)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxne
  let g : Fin (2 * t + 1) → Fin (k + r') := fun j ↦
    Fin.natAdd k ⟨i₀.1 * (2 * t + 1) + j.1, by
      have hi : i₀.1 + 1 ≤ k := i₀.2
      have hmul : (i₀.1 + 1) * (2 * t + 1) ≤ (2 * t + 1) * k := by
        rw [Nat.mul_comm (2 * t + 1) k]
        exact Nat.mul_le_mul_right (2 * t + 1) hi
      have hlt : i₀.1 * (2 * t + 1) + j.1 < (i₀.1 + 1) * (2 * t + 1) := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left j.2 _
      exact lt_of_lt_of_le hlt hmul⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
  have hdisj : (Finset.univ : Finset (Fin (2 * t + 1))).map ⟨g, hg_inj⟩ ⊆
      Finset.univ.filter fun u : Fin (k + r') ↦ enc x₁ u ≠ enc x₂ u := by
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨j, -, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change TauCeti.mkSystematicEncoder red x₁ (g j) ≠ TauCeti.mkSystematicEncoder red x₂ (g j)
    rw [TauCeti.mkSystematicEncoder_natAdd, TauCeti.mkSystematicEncoder_natAdd]
    dsimp [red, g]
    have hdiv : (i₀.1 * (2 * t + 1) + j.1) / (2 * t + 1) = i₀.1 := by
      rw [mul_comm, Nat.mul_add_div (Nat.succ_pos (2 * t)), Nat.div_eq_of_lt j.2, add_zero]
    simpa [Fin.ext_iff, hdiv] using hi₀
  have hham : 2 * t + 1 ≤ hammingDist (enc x₁) (enc x₂) := by
    rw [hammingDist]
    calc 2 * t + 1 = ((Finset.univ : Finset (Fin (2 * t + 1))).map ⟨g, hg_inj⟩).card := by simp
      _ ≤ _ := Finset.card_le_card hdisj
  have hmono : ∀ n, 1 ≤ n →
      hammingDist (enc x₁) (enc x₂) ≤ TauCeti.bSymbolDist n (enc x₁) (enc x₂) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    induction m with
    | zero => rw [TauCeti.bSymbolDist_one]
    | succ m ih => exact (ih (Nat.succ_pos _)).trans (bSymbolDist_le_bSymbolDist_succ (m + 1) _ _)
  exact hham.trans (hmono b hb)

/-- **Section 3, Definition 3.2**: Optimal redundancy `r_b^f(k, t)` of a function-correcting
$b$-symbol code for `f : (Fin k → F) → Y`. (`0` when `f` is constant, since the empty redundancy
encoder `Fin (k + 0) → F` trivially works.) -/
noncomputable def optimalBSymbolFCCRedundancy {F Y : Type*} [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ enc : (Fin k → F) → (Fin (k + r) → F), IsBSymbolFCC f b t enc}

theorem exists_isBSymbolFCC_optimalBSymbolFCCRedundancy {F Y : Type*} [DecidableEq F]
    {k : ℕ} (f : (Fin k → F) → Y) {b : ℕ} (hb : 1 ≤ b) (t : ℕ) :
    ∃ enc : (Fin k → F) → (Fin (k + optimalBSymbolFCCRedundancy f b t) → F),
      IsBSymbolFCC f b t enc := by
  obtain ⟨r, enc, henc⟩ := exists_isBSymbolFCC f hb t
  exact Nat.sInf_mem (⟨r, enc, henc⟩ :
    {r : ℕ | ∃ enc : (Fin k → F) → (Fin (k + r) → F), IsBSymbolFCC f b t enc}.Nonempty)

theorem optimalBSymbolFCCRedundancy_le {F Y : Type*} [DecidableEq F] {k r : ℕ}
    {f : (Fin k → F) → Y} {b t : ℕ} {enc : (Fin k → F) → (Fin (k + r) → F)}
    (henc : IsBSymbolFCC f b t enc) :
    optimalBSymbolFCCRedundancy f b t ≤ r :=
  Nat.sInf_le ⟨enc, henc⟩

theorem le_optimalBSymbolFCCRedundancy_iff {F Y : Type*} [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) {b : ℕ} (hb : 1 ≤ b) (t n : ℕ) :
    n ≤ optimalBSymbolFCCRedundancy f b t ↔
      ∀ (r : ℕ) (enc : (Fin k → F) → (Fin (k + r) → F)), IsBSymbolFCC f b t enc → n ≤ r := by
  refine ⟨fun h r enc henc ↦ h.trans (optimalBSymbolFCCRedundancy_le henc), fun h ↦ ?_⟩
  obtain ⟨enc, henc⟩ := exists_isBSymbolFCC_optimalBSymbolFCCRedundancy f hb t
  exact h _ enc henc

theorem optimalBSymbolFCCRedundancy_eq_zero_of_subsingleton_range {F Y : Type*} [DecidableEq F]
    {k : ℕ} {f : (Fin k → F) → Y} (hf : (Set.range f).Subsingleton) (b t : ℕ) :
    optimalBSymbolFCCRedundancy f b t = 0 := by
  let enc₀ : (Fin k → F) → (Fin (k + 0) → F) :=
    TauCeti.mkSystematicEncoder (fun _ i ↦ Fin.elim0 i)
  refine Nat.eq_zero_of_le_zero (optimalBSymbolFCCRedundancy_le (enc := enc₀) ?_)
  refine ⟨TauCeti.isSystematicEncoder_mkSystematicEncoder _, fun x₁ x₂ hne ↦ ?_⟩
  exact absurd (hf (Set.mem_range_self x₁) (Set.mem_range_self x₂)) hne

end CoreDefs

/-! ### 2. Function-Dependent Graph $G_f^b(k, t, r)$ & Independent-Set Equivalence (Sec. 3.1) -/

section FunctionGraph

/-- Helper encoding a pair `(x, p) ∈ (Fin k → F) × (Fin r → F)` as a concatenated vector in
`Fin (k + r) → F`. -/
def pairWord {F : Type*} {k r : ℕ} (v : (Fin k → F) × (Fin r → F)) : Fin (k + r) → F :=
  Fin.append v.1 v.2

@[simp, grind =]
theorem pairWord_castAdd {F : Type*} {k r : ℕ} (v : (Fin k → F) × (Fin r → F)) (i : Fin k) :
    pairWord v (Fin.castAdd r i) = v.1 i := by
  simp [pairWord]

@[simp, grind =]
theorem pairWord_natAdd {F : Type*} {k r : ℕ} (v : (Fin k → F) × (Fin r → F)) (j : Fin r) :
    pairWord v (Fin.natAdd k j) = v.2 j := by
  simp [pairWord]

theorem pairWord_injective {F : Type*} {k r : ℕ} :
    Function.Injective (pairWord (F := F) (k := k) (r := r)) := by
  intro ⟨x₁, p₁⟩ ⟨x₂, p₂⟩ h
  ext i
  · exact (pairWord_castAdd (x₁, p₁) i).symm.trans
      ((congrFun h (Fin.castAdd r i)).trans (pairWord_castAdd (x₂, p₂) i))
  · exact (pairWord_natAdd (x₁, p₁) i).symm.trans
      ((congrFun h (Fin.natAdd k i)).trans (pairWord_natAdd (x₂, p₂) i))

/-- **Section 3.1 Definition**: The function-dependent graph `G_f^b(k, t, r)` on vertices
`(Fin k → F) × (Fin r → F)`, where distinct vertices `(x₁, p₁)` and `(x₂, p₂)` are adjacent iff
`x₁ = x₂` or `(f x₁ ≠ f x₂ ∧ bSymbolDist b (pairWord (x₁, p₁)) (pairWord (x₂, p₂)) < 2 * t + 1)`.
-/
def functionDepGraph {F Y : Type*} [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (b t r : ℕ) : SimpleGraph ((Fin k → F) × (Fin r → F)) where
  Adj v₁ v₂ :=
    v₁ ≠ v₂ ∧
      (v₁.1 = v₂.1 ∨
        (f v₁.1 ≠ f v₂.1 ∧
          TauCeti.bSymbolDist b (pairWord v₁) (pairWord v₂) < 2 * t + 1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun h1 ↦ Or.inl h1.symm) fun ⟨hf, hd⟩ ↦
    Or.inr ⟨hf.symm, by rwa [TauCeti.bSymbolDist_comm]⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

@[simp]
theorem functionDepGraph_adj {F Y : Type*} [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (b t r : ℕ) (v₁ v₂ : (Fin k → F) × (Fin r → F)) :
    (functionDepGraph f b t r).Adj v₁ v₂ ↔
      v₁ ≠ v₂ ∧
        (v₁.1 = v₂.1 ∨
          (f v₁.1 ≠ f v₂.1 ∧
            TauCeti.bSymbolDist b (pairWord v₁) (pairWord v₂) < 2 * t + 1)) :=
  Iff.rfl

/-- An independent set `I` of size `(Fintype.card F) ^ k` in `functionDepGraph f b t r` yields
a function-correcting $b$-symbol code of redundancy `r`, and conversely every FCBC of redundancy `r`
yields a `(Fintype.card F) ^ k`-element independent set in `functionDepGraph f b t r`. -/
theorem exists_isIndepSet_functionDepGraph_iff_exists_isBSymbolFCC {F Y : Type*}
    [Fintype F] [DecidableEq F] {k : ℕ} (f : (Fin k → F) → Y) (b t r : ℕ) :
    (∃ I : Finset ((Fin k → F) × (Fin r → F)),
        (functionDepGraph f b t r).IsIndepSet (I : Set _) ∧ I.card = Fintype.card F ^ k) ↔
      ∃ enc : (Fin k → F) → (Fin (k + r) → F), IsBSymbolFCC f b t enc := by
  classical
  constructor
  · rintro ⟨I, hI, hcard⟩
    have hinj : Set.InjOn Prod.fst (I : Set ((Fin k → F) × (Fin r → F))) := by
      intro v₁ hv₁ v₂ hv₂ heq
      by_contra hne
      exact absurd (Or.inl heq : v₁.1 = v₂.1 ∨ _)
        (fun h ↦ hI hv₁ hv₂ hne ⟨hne, h⟩)
    have himg : I.image Prod.fst = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hinj, hcard]
      simp [Fintype.card_fin]
    have hex_p : ∀ x : Fin k → F, ∃ p : Fin r → F, (x, p) ∈ I := fun x ↦ by
      have hx : x ∈ I.image Prod.fst := himg ▸ Finset.mem_univ x
      rcases Finset.mem_image.mp hx with ⟨⟨x', p'⟩, hp, rfl⟩
      exact ⟨p', hp⟩
    let p : (Fin k → F) → (Fin r → F) := fun x ↦ (hex_p x).choose
    refine ⟨TauCeti.mkSystematicEncoder p,
      TauCeti.isSystematicEncoder_mkSystematicEncoder p, fun x₁ x₂ hfx ↦ ?_⟩
    have hv₁ : (x₁, p x₁) ∈ I := (hex_p x₁).choose_spec
    have hv₂ : (x₂, p x₂) ∈ I := (hex_p x₂).choose_spec
    have hne : (x₁, p x₁) ≠ (x₂, p x₂) := fun h ↦ hfx (congrArg f (congrArg Prod.fst h))
    by_contra hlt
    push Not at hlt
    have hadj : (functionDepGraph f b t r).Adj (x₁, p x₁) (x₂, p x₂) := by
      refine ⟨hne, Or.inr ⟨hfx, ?_⟩⟩
      simpa only [pairWord, TauCeti.mkSystematicEncoder_def] using hlt
    exact hI hv₁ hv₂ hne hadj
  · rintro ⟨enc, hsys, hdist⟩
    let I : Finset ((Fin k → F) × (Fin r → F)) :=
      Finset.univ.image fun x ↦ (x, TauCeti.redundancyPart enc x)
    refine ⟨I, ?_, ?_⟩
    · intro v₁ hv₁ v₂ hv₂ hne hadj
      rcases Finset.mem_image.mp hv₁ with ⟨x₁, -, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨x₂, -, rfl⟩
      rcases hadj with ⟨-, h1 | ⟨hfx, hlt⟩⟩
      · exact absurd h1 fun h1' ↦ hne (Prod.ext h1' (congrArg (TauCeti.redundancyPart enc) h1'))
      · have henc₁ : pairWord (x₁, TauCeti.redundancyPart enc x₁) = enc x₁ := by
          simpa [pairWord, TauCeti.mkSystematicEncoder_def] using
            (eq_mkSystematicEncoder_of_isSystematicEncoder hsys x₁).symm
        have henc₂ : pairWord (x₂, TauCeti.redundancyPart enc x₂) = enc x₂ := by
          simpa [pairWord, TauCeti.mkSystematicEncoder_def] using
            (eq_mkSystematicEncoder_of_isSystematicEncoder hsys x₂).symm
        rw [henc₁, henc₂] at hlt
        have hd := hdist x₁ x₂ hfx
        omega
    · rw [Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- Minimum `r` for which `functionDepGraph f b t r` contains an independent set of size
`(Fintype.card F) ^ k` (`γ_f^b(k, t)` in Section 3.1). -/
noncomputable def gammaBSymbolFCC {F Y : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ I : Finset ((Fin k → F) × (Fin r → F)),
    (functionDepGraph f b t r).IsIndepSet (I : Set _) ∧ I.card = Fintype.card F ^ k}

/-- **Section 3.1 Equivalence**: `gammaBSymbolFCC f b t = optimalBSymbolFCCRedundancy f b t`. -/
theorem gammaBSymbolFCC_eq_optimalBSymbolFCCRedundancy {F Y : Type*} [Fintype F] [DecidableEq F]
    {k : ℕ} (f : (Fin k → F) → Y) (b t : ℕ) :
    gammaBSymbolFCC f b t = optimalBSymbolFCCRedundancy f b t := by
  simp_rw [gammaBSymbolFCC, optimalBSymbolFCCRedundancy,
    exists_isIndepSet_functionDepGraph_iff_exists_isBSymbolFCC]

end FunctionGraph

/-! ### 3. Irregular Distance Matrices Associated with $f$ (Sections 3.2 & 3.3) -/

section DistanceMatrices

/-- Lower distance matrix `B_f^{(1)}(t, x_0, ..., x_{M-1})` (Sec. 3.2, Def. 3.4). -/
noncomputable def bSymbolDistMatrix₁ {F Y : Type*} [DecidableEq F] {k M : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (x : Fin M → Fin k → F) :
    Matrix (Fin M) (Fin M) ℕ :=
  Matrix.of fun i j ↦
    @ite _ (f (x i) = f (x j)) (Classical.propDecidable _) 0
      ((2 * t + 2 - b) - TauCeti.bSymbolDist b (x i) (x j))

@[simp, grind =]
theorem bSymbolDistMatrix₁_apply {F Y : Type*} [DecidableEq F] {k M : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (x : Fin M → Fin k → F) (i j : Fin M) :
    bSymbolDistMatrix₁ f b t x i j =
      @ite _ (f (x i) = f (x j)) (Classical.propDecidable _) 0
        ((2 * t + 2 - b) - TauCeti.bSymbolDist b (x i) (x j)) := by
  simp [bSymbolDistMatrix₁]

/-- Upper distance matrix `B_f^{(2)}(t, x_0, ..., x_{M-1})` (Sec. 3.2, Def. 3.4). -/
noncomputable def bSymbolDistMatrix₂ {F Y : Type*} [DecidableEq F] {k M : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (x : Fin M → Fin k → F) :
    Matrix (Fin M) (Fin M) ℕ :=
  Matrix.of fun i j ↦
    @ite _ (f (x i) = f (x j)) (Classical.propDecidable _) 0
      ((2 * t + b) - TauCeti.bSymbolDist b (x i) (x j))

@[simp, grind =]
theorem bSymbolDistMatrix₂_apply {F Y : Type*} [DecidableEq F] {k M : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (x : Fin M → Fin k → F) (i j : Fin M) :
    bSymbolDistMatrix₂ f b t x i j =
      @ite _ (f (x i) = f (x j)) (Classical.propDecidable _) 0
        ((2 * t + b) - TauCeti.bSymbolDist b (x i) (x j)) := by
  simp [bSymbolDistMatrix₂]

/-- Shorthand full-space matrix `B_f^{(1)}(t)` indexed by `Fin (Fintype.card (Fin k → F))` via
`Fintype.equivFin`. -/
noncomputable def fullBSymbolDistMatrix₁ {F Y : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) :
    Matrix (Fin (Fintype.card (Fin k → F))) (Fin (Fintype.card (Fin k → F))) ℕ :=
  bSymbolDistMatrix₁ f b t (Fintype.equivFin (Fin k → F)).symm

/-- Shorthand full-space matrix `B_f^{(2)}(t)` indexed by `Fin (Fintype.card (Fin k → F))` via
`Fintype.equivFin`. -/
noncomputable def fullBSymbolDistMatrix₂ {F Y : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) :
    Matrix (Fin (Fintype.card (Fin k → F))) (Fin (Fintype.card (Fin k → F))) ℕ :=
  bSymbolDistMatrix₂ f b t (Fintype.equivFin (Fin k → F)).symm

@[simp, grind =]
theorem fullBSymbolDistMatrix₁_apply {F Y : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (i j : Fin (Fintype.card (Fin k → F))) :
    fullBSymbolDistMatrix₁ f b t i j =
      bSymbolDistMatrix₁ f b t (Fintype.equivFin (Fin k → F)).symm i j := by
  simp [fullBSymbolDistMatrix₁]

@[simp, grind =]
theorem fullBSymbolDistMatrix₂_apply {F Y : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (i j : Fin (Fintype.card (Fin k → F))) :
    fullBSymbolDistMatrix₂ f b t i j =
      bSymbolDistMatrix₂ f b t (Fintype.equivFin (Fin k → F)).symm i j := by
  simp [fullBSymbolDistMatrix₂]

/-- **Section 3.3, Definition 3.6**: Minimum $b$-symbol distance `d_b^f(y₁, y₂)` between two
information vectors `x₁, x₂ : Fin k → F` satisfying `f x₁ = y₁` and `f x₂ = y₂`
(`0` if either fiber is empty). -/
noncomputable def funcValBSymbolDist {F Y : Type*} [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (b : ℕ) (y₁ y₂ : Y) : ℕ :=
  sInf {d : ℕ | ∃ x₁ x₂ : Fin k → F, f x₁ = y₁ ∧ f x₂ = y₂ ∧ TauCeti.bSymbolDist b x₁ x₂ = d}

theorem funcValBSymbolDist_le {F Y : Type*} [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (b : ℕ) {x₁ x₂ : Fin k → F} :
    funcValBSymbolDist f b (f x₁) (f x₂) ≤ TauCeti.bSymbolDist b x₁ x₂ :=
  Nat.sInf_le ⟨x₁, x₂, rfl, rfl, rfl⟩

theorem exists_eq_funcValBSymbolDist {F Y : Type*} [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (b : ℕ) {y₁ y₂ : Y}
    (hy₁ : y₁ ∈ Set.range f) (hy₂ : y₂ ∈ Set.range f) :
    ∃ x₁ x₂ : Fin k → F, f x₁ = y₁ ∧ f x₂ = y₂ ∧
      TauCeti.bSymbolDist b x₁ x₂ = funcValBSymbolDist f b y₁ y₂ := by
  obtain ⟨x₁, rfl⟩ := hy₁
  obtain ⟨x₂, rfl⟩ := hy₂
  exact Nat.sInf_mem (⟨TauCeti.bSymbolDist b x₁ x₂, x₁, x₂, rfl, rfl, rfl⟩ :
    {d : ℕ | ∃ a c : Fin k → F, f a = f x₁ ∧ f c = f x₂ ∧
      TauCeti.bSymbolDist b a c = d}.Nonempty)

/-- **Section 3.3, Definition 3.7 (`B_f^{(1)}(t, f_1, ..., f_E)`)**: Function $b$-distance matrix
of order `E` associated with an enumeration `vals : Fin E → Y` of `Set.range f`. -/
noncomputable def funcBSymbolDistMatrix₁ {F Y : Type*} [DecidableEq F] {k E : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (vals : Fin E → Y) : Matrix (Fin E) (Fin E) ℕ :=
  Matrix.of fun i j ↦
    if i = j then 0 else (2 * t + 2 - b) - funcValBSymbolDist f b (vals i) (vals j)

@[simp, grind =]
theorem funcBSymbolDistMatrix₁_apply {F Y : Type*} [DecidableEq F] {k E : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (vals : Fin E → Y) (i j : Fin E) :
    funcBSymbolDistMatrix₁ f b t vals i j =
      if i = j then 0 else (2 * t + 2 - b) - funcValBSymbolDist f b (vals i) (vals j) := by
  simp [funcBSymbolDistMatrix₁]

/-- **Section 3.3, Definition 3.7 (`B_f^{(2)}(t, f_1, ..., f_E)`)**: Function $b$-distance matrix
of order `E` associated with an enumeration `vals : Fin E → Y` of `Set.range f`. -/
noncomputable def funcBSymbolDistMatrix₂ {F Y : Type*} [DecidableEq F] {k E : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (vals : Fin E → Y) : Matrix (Fin E) (Fin E) ℕ :=
  Matrix.of fun i j ↦
    if i = j then 0 else (2 * t + b) - funcValBSymbolDist f b (vals i) (vals j)

@[simp, grind =]
theorem funcBSymbolDistMatrix₂_apply {F Y : Type*} [DecidableEq F] {k E : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (vals : Fin E → Y) (i j : Fin E) :
    funcBSymbolDistMatrix₂ f b t vals i j =
      if i = j then 0 else (2 * t + b) - funcValBSymbolDist f b (vals i) (vals j) := by
  simp [funcBSymbolDistMatrix₂]

end DistanceMatrices

end Papers.arxiv_2503_12894
