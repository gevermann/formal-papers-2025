module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander V. Gheorghiu, "On an inferential semantics for intuitionistic sentential logic",
arXiv:2503.05360, https://arxiv.org/abs/2503.05360 (Journal of Logic and Computation, 2025).
Original paper copyright (c) 2025 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Logic.Intuitionistic.Lindenbaum

/-!
# Cut-Free Single-Succedent Sequent Calculus for Intuitionistic Sentential Logic

Cut-free height-bounded single-succedent intuitionistic sequent calculus (`IntG3DerivN` and
`IntG3Deriv`) over `IntFormula P`, establishing height-preserving weakening, admissibility of
identity and cut, subformula restriction, and deductive equivalence with `IntProvable`.

## Main declarations

- `IntFormula.formulaSize`: syntactic size measure used for structural cut elimination.
- `IntG3DerivN`, `IntG3Deriv`: height-indexed and cut-free single-succedent intuitionistic
  sequent derivability relations on list contexts.
- `IntG3DerivN.weaken`, `IntG3DerivN.mono_height`, `IntG3Deriv.weaken`: structural weakening,
  contraction, and exchange.
- `IntG3Deriv.id`, `IntG3Deriv.cut`: admissibility of general identity and cut.
- `IntProvable.of_intG3Deriv`, `IntG3Deriv.of_intProvable`, `IntProvable.iff_intG3Deriv`,
  `IntProvable.empty_iff_intG3Deriv`: equivalence between `IntProvable` and cut-free
  `IntG3Deriv`.
- `IntG3Deriv.not_empty_bot`, `IntG3Deriv.exists_empty`: non-vacuity and consistency checks.

## Source correspondence

- Supporting cut-free proof-theoretic infrastructure for Sections 3–4 of
  `main.tex` (Mints' clausal representation theorem
  `\label{lem:mints}` and modified Mints' theorem `\label{lem:mod-mints}`).
-/

@[expose] public section

universe u

namespace Papers.arxiv_2503_05360

namespace IntFormula

open _root_.IntFormula

section Size

variable {P : Type u}

/-- Syntactic AST size of an intuitionistic formula `φ : IntFormula P`. -/
def formulaSize : IntFormula P → ℕ
  | .var _ | .bot => 1
  | .and φ ψ | .or φ ψ | .imp φ ψ => formulaSize φ + formulaSize ψ + 1

/-- Atomic variables have syntactic size `1`. -/
@[simp, grind =] lemma formulaSize_var (p : P) : formulaSize (var p) = 1 := rfl

/-- Falsum `bot` has syntactic size `1`. -/
@[simp, grind =] lemma formulaSize_bot : formulaSize (bot : IntFormula P) = 1 := rfl

/-- Conjunction size equals `formulaSize φ + formulaSize ψ + 1`. -/
@[simp, grind =] lemma formulaSize_and (φ ψ : IntFormula P) :
    formulaSize (φ.and ψ) = formulaSize φ + formulaSize ψ + 1 := rfl

/-- Disjunction size equals `formulaSize φ + formulaSize ψ + 1`. -/
@[simp, grind =] lemma formulaSize_or (φ ψ : IntFormula P) :
    formulaSize (φ.or ψ) = formulaSize φ + formulaSize ψ + 1 := rfl

/-- Implication size equals `formulaSize φ + formulaSize ψ + 1`. -/
@[simp, grind =] lemma formulaSize_imp (φ ψ : IntFormula P) :
    formulaSize (φ.imp ψ) = formulaSize φ + formulaSize ψ + 1 := rfl

end Size

end IntFormula

section SequentCalculus

/-- Height-bounded cut-free single-succedent intuitionistic sequent calculus (`G3ip`) on list
contexts `Γ : List (IntFormula P)` with membership-based left rules so weakening, exchange, and
contraction hold height-preservingly. -/
inductive IntG3DerivN {P : Type u} : ℕ → List (IntFormula P) → IntFormula P → Prop where
  /-- Atomic initial sequent: `Γ ⊢ p` when `var p ∈ Γ`. -/
  | ax {n : ℕ} {Γ : List (IntFormula P)} {p : P} :
      IntFormula.var p ∈ Γ → IntG3DerivN n Γ (.var p)
  /-- Left falsum rule: `Γ ⊢ ψ` when `⊥ ∈ Γ`. -/
  | botL {n : ℕ} {Γ : List (IntFormula P)} {ψ : IntFormula P} :
      IntFormula.bot ∈ Γ → IntG3DerivN n Γ ψ
  /-- Right conjunction introduction. -/
  | andR {n : ℕ} {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
      IntG3DerivN n Γ φ → IntG3DerivN n Γ ψ → IntG3DerivN (n + 1) Γ (φ.and ψ)
  /-- Left conjunction elimination. -/
  | andL {n : ℕ} {Γ : List (IntFormula P)} {φ ψ χ : IntFormula P} :
      (φ.and ψ) ∈ Γ → IntG3DerivN n (φ :: ψ :: Γ) χ → IntG3DerivN (n + 1) Γ χ
  /-- Right disjunction left injection. -/
  | orR₁ {n : ℕ} {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
      IntG3DerivN n Γ φ → IntG3DerivN (n + 1) Γ (φ.or ψ)
  /-- Right disjunction right injection. -/
  | orR₂ {n : ℕ} {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
      IntG3DerivN n Γ ψ → IntG3DerivN (n + 1) Γ (φ.or ψ)
  /-- Left disjunction elimination. -/
  | orL {n : ℕ} {Γ : List (IntFormula P)} {φ ψ χ : IntFormula P} :
      (φ.or ψ) ∈ Γ → IntG3DerivN n (φ :: Γ) χ → IntG3DerivN n (ψ :: Γ) χ →
      IntG3DerivN (n + 1) Γ χ
  /-- Right implication introduction. -/
  | impR {n : ℕ} {Γ : List (IntFormula P)} {φ ψ : IntFormula P} :
      IntG3DerivN n (φ :: Γ) ψ → IntG3DerivN (n + 1) Γ (φ.imp ψ)
  /-- Left implication elimination (with principal implication retained for contraction). -/
  | impL {n : ℕ} {Γ : List (IntFormula P)} {φ ψ χ : IntFormula P} :
      (φ.imp ψ) ∈ Γ → IntG3DerivN n Γ φ → IntG3DerivN n (ψ :: Γ) χ →
      IntG3DerivN (n + 1) Γ χ

/-- Cut-free single-succedent intuitionistic sequent derivability `Γ ⇒ φ`. -/
def IntG3Deriv {P : Type u} (Γ : List (IntFormula P)) (φ : IntFormula P) : Prop :=
  ∃ n : ℕ, IntG3DerivN n Γ φ

/-- Definitional unfolding of `IntG3Deriv`. -/
lemma intG3Deriv_def {P : Type u} (Γ : List (IntFormula P)) (φ : IntFormula P) :
    IntG3Deriv Γ φ = ∃ n : ℕ, IntG3DerivN n Γ φ := rfl

namespace IntG3DerivN

variable {P : Type u}

/-- Height-preserving structural weakening, exchange, and contraction for `IntG3DerivN`: if every
formula in `Γ` belongs to `Δ`, then any height-`n` derivation from `Γ` yields a height-`n`
derivation from `Δ`. -/
theorem weaken {n : ℕ} {Γ Δ : List (IntFormula P)} {ψ : IntFormula P}
    (hsub : ∀ x ∈ Γ, x ∈ Δ) (h : IntG3DerivN n Γ ψ) : IntG3DerivN n Δ ψ := by
  induction h generalizing Δ with
  | ax hp => exact .ax (hsub _ hp)
  | botL hb => exact .botL (hsub _ hb)
  | andR _ _ ih₁ ih₂ => exact .andR (ih₁ hsub) (ih₂ hsub)
  | andL hm _ ih =>
    refine .andL (hsub _ hm) (ih fun x hx ↦ ?_)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub _ hx))
  | orR₁ _ ih => exact .orR₁ (ih hsub)
  | orR₂ _ ih => exact .orR₂ (ih hsub)
  | orL hm _ _ ih₁ ih₂ =>
    refine .orL (hsub _ hm) (ih₁ fun x hx ↦ ?_) (ih₂ fun x hx ↦ ?_)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub _ hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub _ hx)
  | impR _ ih =>
    refine .impR (ih fun x hx ↦ ?_)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub _ hx)
  | impL hm _ _ ih₁ ih₂ =>
    refine .impL (hsub _ hm) (ih₁ hsub) (ih₂ fun x hx ↦ ?_)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub _ hx)

/-- Height monotonicity for `IntG3DerivN`. -/
theorem mono_height {n m : ℕ} {Γ : List (IntFormula P)} {ψ : IntFormula P}
    (hle : n ≤ m) (h : IntG3DerivN n Γ ψ) : IntG3DerivN m Γ ψ := by
  induction h generalizing m with
  | ax hp => exact .ax hp
  | botL hb => exact .botL hb
  | andR _ _ ih₁ ih₂ =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .andR (ih₁ (Nat.succ_le_succ_iff.mp hle)) (ih₂ (Nat.succ_le_succ_iff.mp hle))
  | andL hm _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .andL hm (ih (Nat.succ_le_succ_iff.mp hle))
  | orR₁ _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .orR₁ (ih (Nat.succ_le_succ_iff.mp hle))
  | orR₂ _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .orR₂ (ih (Nat.succ_le_succ_iff.mp hle))
  | orL hm _ _ ih₁ ih₂ =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .orL hm (ih₁ (Nat.succ_le_succ_iff.mp hle)) (ih₂ (Nat.succ_le_succ_iff.mp hle))
  | impR _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .impR (ih (Nat.succ_le_succ_iff.mp hle))
  | impL hm _ _ ih₁ ih₂ =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .impL hm (ih₁ (Nat.succ_le_succ_iff.mp hle)) (ih₂ (Nat.succ_le_succ_iff.mp hle))

end IntG3DerivN

namespace IntG3Deriv

variable {P : Type u}

/-- Atomic initial rule for `IntG3Deriv`. -/
theorem ax {Γ : List (IntFormula P)} {p : P} (h : IntFormula.var p ∈ Γ) :
    IntG3Deriv Γ (.var p) :=
  ⟨0, .ax h⟩

/-- Falsum left rule for `IntG3Deriv`. -/
theorem botL {Γ : List (IntFormula P)} {ψ : IntFormula P} (h : IntFormula.bot ∈ Γ) :
    IntG3Deriv Γ ψ :=
  ⟨0, .botL h⟩

/-- Conjunction right rule for `IntG3Deriv`. -/
theorem andR {Γ : List (IntFormula P)} {φ ψ : IntFormula P}
    (h₁ : IntG3Deriv Γ φ) (h₂ : IntG3Deriv Γ ψ) : IntG3Deriv Γ (φ.and ψ) :=
  let ⟨n₁, d₁⟩ := h₁
  let ⟨n₂, d₂⟩ := h₂
  ⟨max n₁ n₂ + 1, .andR (d₁.mono_height (le_max_left _ _)) (d₂.mono_height (le_max_right _ _))⟩

/-- Conjunction left rule for `IntG3Deriv`. -/
theorem andL {Γ : List (IntFormula P)} {φ ψ χ : IntFormula P}
    (hm : (φ.and ψ) ∈ Γ) (h : IntG3Deriv (φ :: ψ :: Γ) χ) : IntG3Deriv Γ χ :=
  let ⟨n, d⟩ := h
  ⟨n + 1, .andL hm d⟩

/-- Disjunction left injection rule for `IntG3Deriv`. -/
theorem orR₁ {Γ : List (IntFormula P)} {φ ψ : IntFormula P} (h : IntG3Deriv Γ φ) :
    IntG3Deriv Γ (φ.or ψ) :=
  let ⟨n, d⟩ := h
  ⟨n + 1, .orR₁ d⟩

/-- Disjunction right injection rule for `IntG3Deriv`. -/
theorem orR₂ {Γ : List (IntFormula P)} {φ ψ : IntFormula P} (h : IntG3Deriv Γ ψ) :
    IntG3Deriv Γ (φ.or ψ) :=
  let ⟨n, d⟩ := h
  ⟨n + 1, .orR₂ d⟩

/-- Disjunction left rule for `IntG3Deriv`. -/
theorem orL {Γ : List (IntFormula P)} {φ ψ χ : IntFormula P}
    (hm : (φ.or ψ) ∈ Γ) (h₁ : IntG3Deriv (φ :: Γ) χ) (h₂ : IntG3Deriv (ψ :: Γ) χ) :
    IntG3Deriv Γ χ :=
  let ⟨n₁, d₁⟩ := h₁
  let ⟨n₂, d₂⟩ := h₂
  ⟨max n₁ n₂ + 1, .orL hm (d₁.mono_height (le_max_left _ _)) (d₂.mono_height (le_max_right _ _))⟩

/-- Implication right rule for `IntG3Deriv`. -/
theorem impR {Γ : List (IntFormula P)} {φ ψ : IntFormula P} (h : IntG3Deriv (φ :: Γ) ψ) :
    IntG3Deriv Γ (φ.imp ψ) :=
  let ⟨n, d⟩ := h
  ⟨n + 1, .impR d⟩

/-- Implication left rule for `IntG3Deriv`. -/
theorem impL {Γ : List (IntFormula P)} {φ ψ χ : IntFormula P}
    (hm : (φ.imp ψ) ∈ Γ) (h₁ : IntG3Deriv Γ φ) (h₂ : IntG3Deriv (ψ :: Γ) χ) :
    IntG3Deriv Γ χ :=
  let ⟨n₁, d₁⟩ := h₁
  let ⟨n₂, d₂⟩ := h₂
  ⟨max n₁ n₂ + 1, .impL hm (d₁.mono_height (le_max_left _ _)) (d₂.mono_height (le_max_right _ _))⟩

/-- Weakening, exchange, and contraction for `IntG3Deriv`. -/
theorem weaken {Γ Δ : List (IntFormula P)} {ψ : IntFormula P}
    (hsub : ∀ x ∈ Γ, x ∈ Δ) (h : IntG3Deriv Γ ψ) : IntG3Deriv Δ ψ :=
  let ⟨n, d⟩ := h
  ⟨n, d.weaken hsub⟩

/-- Admissibility of general identity `Γ ⊢ φ` whenever `φ ∈ Γ`. -/
theorem id {Γ : List (IntFormula P)} {φ : IntFormula P} (h : φ ∈ Γ) : IntG3Deriv Γ φ := by
  induction φ generalizing Γ with
  | var p => exact ax h
  | bot => exact botL h
  | and a b iha ihb =>
    refine andL h (andR ?_ ?_)
    · exact iha List.mem_cons_self
    · exact ihb (List.mem_cons_of_mem _ List.mem_cons_self)
  | or a b iha ihb =>
    exact orL h (orR₁ (iha List.mem_cons_self)) (orR₂ (ihb List.mem_cons_self))
  | imp a b iha ihb =>
    exact impR (impL (List.mem_cons_of_mem _ h) (iha List.mem_cons_self) (ihb List.mem_cons_self))

private theorem weaken_cons {n : ℕ} {Γ : List (IntFormula P)}
    {a ψ : IntFormula P} (h : IntG3DerivN n Γ ψ) : IntG3DerivN n (a :: Γ) ψ :=
  h.weaken fun _ hx ↦ List.mem_cons_of_mem _ hx

private theorem weaken_cons₂ {n : ℕ} {Γ : List (IntFormula P)}
    {a b ψ : IntFormula P} (h : IntG3DerivN n Γ ψ) : IntG3DerivN n (a :: b :: Γ) ψ :=
  h.weaken fun _ hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)

private theorem weaken_swap {n : ℕ} {Γ : List (IntFormula P)}
    {a b ψ : IntFormula P} (h : IntG3DerivN n (a :: b :: Γ) ψ) :
    IntG3DerivN n (b :: a :: Γ) ψ :=
  h.weaken fun _ hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)

private theorem weaken_swap₂ {n : ℕ} {Γ : List (IntFormula P)}
    {a b c ψ : IntFormula P} (h : IntG3DerivN n (a :: b :: c :: Γ) ψ) :
    IntG3DerivN n (c :: a :: b :: Γ) ψ :=
  h.weaken fun _ hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

private theorem weaken_ins {n : ℕ} {Γ : List (IntFormula P)}
    {a b ψ : IntFormula P} (h : IntG3DerivN n (a :: Γ) ψ) :
    IntG3DerivN n (a :: b :: Γ) ψ :=
  h.weaken fun _ hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)

private theorem weaken_ins₂ {n : ℕ} {Γ : List (IntFormula P)}
    {a b c ψ : IntFormula P} (h : IntG3DerivN n (a :: Γ) ψ) :
    IntG3DerivN n (a :: b :: c :: Γ) ψ :=
  h.weaken fun _ hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

private theorem cut_aux : ∀ (s : ℕ), ∀ {φ : IntFormula P}, IntFormula.formulaSize φ ≤ s →
    ∀ (k : ℕ), ∀ {n₁ n₂ : ℕ} {Γ : List (IntFormula P)} {ψ : IntFormula P},
      n₁ + n₂ ≤ k →
      IntG3DerivN n₁ Γ φ → IntG3DerivN n₂ (φ :: Γ) ψ → IntG3Deriv Γ ψ := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ihS =>
    intro φ hφ k
    induction k using Nat.strong_induction_on with
    | ind k ihK =>
      intro n₁ n₂ Γ ψ hk d₁ d₂
      have cutS : ∀ {θ : IntFormula P}, IntFormula.formulaSize θ < IntFormula.formulaSize φ →
          ∀ {Δ : List (IntFormula P)} {χ : IntFormula P},
            IntG3Deriv Δ θ → IntG3Deriv (θ :: Δ) χ → IntG3Deriv Δ χ := by
        intro θ hθ Δ χ ⟨m₁, dm₁⟩ ⟨m₂, dm₂⟩
        exact ihS (IntFormula.formulaSize θ) (lt_of_lt_of_le hθ hφ) le_rfl (m₁ + m₂) le_rfl dm₁ dm₂
      have cutK : ∀ {m₁ m₂ : ℕ} {Δ : List (IntFormula P)} {χ : IntFormula P},
          m₁ + m₂ < n₁ + n₂ →
          IntG3DerivN m₁ Δ φ → IntG3DerivN m₂ (φ :: Δ) χ → IntG3Deriv Δ χ := by
        intro m₁ m₂ Δ χ hm dm₁ dm₂
        exact ihK (m₁ + m₂) (lt_of_lt_of_le hm hk) le_rfl dm₁ dm₂
      cases d₂ with
      | ax hq =>
        rcases List.mem_cons.mp hq with heq | hqΓ
        · exact ⟨n₁, heq ▸ d₁⟩
        · exact ax hqΓ
      | botL hb =>
        rcases List.mem_cons.mp hb with heq | hbΓ
        · subst heq
          have hd₂bot : IntG3DerivN n₂ (.bot :: Γ) ψ := .botL List.mem_cons_self
          cases d₁ with
          | botL hb' => exact botL hb'
          | andL hm d₁' => exact andL hm (cutK (by omega) d₁' (weaken_ins₂ hd₂bot))
          | orL hm d₁a d₁b =>
            exact orL hm (cutK (by omega) d₁a (weaken_ins hd₂bot))
              (cutK (by omega) d₁b (weaken_ins hd₂bot))
          | impL hm d₁a d₁b =>
            exact impL hm ⟨_, d₁a⟩ (cutK (by omega) d₁b (weaken_ins hd₂bot))
        · exact botL hbΓ
      | andR d₂a d₂b => exact andR (cutK (by omega) d₁ d₂a) (cutK (by omega) d₁ d₂b)
      | @andL m₂ _ c d _ hm d₂' =>
        have hsub' : IntG3Deriv (c :: d :: Γ) ψ :=
          cutK (by omega) (weaken_cons₂ d₁) (weaken_swap₂ d₂')
        rcases List.mem_cons.mp hm with heq | hmΓ
        · cases heq
          have hd₂ : IntG3DerivN (m₂ + 1) ((c.and d) :: Γ) ψ := .andL hm d₂'
          cases d₁ with
          | botL hb' => exact botL hb'
          | andL hm' d₁' => exact andL hm' (cutK (by omega) d₁' (weaken_ins₂ hd₂))
          | orL hm' d₁a d₁b =>
            exact orL hm' (cutK (by omega) d₁a (weaken_ins hd₂))
              (cutK (by omega) d₁b (weaken_ins hd₂))
          | impL hm' d₁a d₁b => exact impL hm' ⟨_, d₁a⟩ (cutK (by omega) d₁b (weaken_ins hd₂))
          | andR d₁a d₁b =>
            have h₁ : IntG3Deriv (d :: Γ) ψ :=
              cutS (by simp; omega) ⟨_, weaken_cons d₁a⟩ (hsub'.weaken fun x hx ↦ by
                rcases List.mem_cons.mp hx with rfl | hx
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ hx)
            exact cutS (by simp; omega) ⟨_, d₁b⟩ h₁
        · exact andL hmΓ hsub'
      | orR₁ d₂a => exact orR₁ (cutK (by omega) d₁ d₂a)
      | orR₂ d₂b => exact orR₂ (cutK (by omega) d₁ d₂b)
      | @orL m₂ _ c d _ hm d₂a d₂b =>
        have ha : IntG3Deriv (c :: Γ) ψ := cutK (by omega) (weaken_cons d₁) (weaken_swap d₂a)
        have hb : IntG3Deriv (d :: Γ) ψ := cutK (by omega) (weaken_cons d₁) (weaken_swap d₂b)
        rcases List.mem_cons.mp hm with heq | hmΓ
        · cases heq
          have hd₂ : IntG3DerivN (m₂ + 1) ((c.or d) :: Γ) ψ := .orL hm d₂a d₂b
          cases d₁ with
          | botL hb' => exact botL hb'
          | andL hm' d₁' => exact andL hm' (cutK (by omega) d₁' (weaken_ins₂ hd₂))
          | orL hm' d₁a d₁b =>
            exact orL hm' (cutK (by omega) d₁a (weaken_ins hd₂))
              (cutK (by omega) d₁b (weaken_ins hd₂))
          | impL hm' d₁a d₁b => exact impL hm' ⟨_, d₁a⟩ (cutK (by omega) d₁b (weaken_ins hd₂))
          | orR₁ d₁a => exact cutS (by simp; omega) ⟨_, d₁a⟩ ha
          | orR₂ d₁b => exact cutS (by simp; omega) ⟨_, d₁b⟩ hb
        · exact orL hmΓ ha hb
      | impR d₂' => exact impR (cutK (by omega) (weaken_cons d₁) (weaken_swap d₂'))
      | @impL m₂ _ c d _ hm d₂a d₂b =>
        have ha : IntG3Deriv Γ c := cutK (by omega) d₁ d₂a
        have hb : IntG3Deriv (d :: Γ) ψ := cutK (by omega) (weaken_cons d₁) (weaken_swap d₂b)
        rcases List.mem_cons.mp hm with heq | hmΓ
        · cases heq
          have hd₂ : IntG3DerivN (m₂ + 1) ((c.imp d) :: Γ) ψ := .impL hm d₂a d₂b
          cases d₁ with
          | botL hb' => exact botL hb'
          | andL hm' d₁' => exact andL hm' (cutK (by omega) d₁' (weaken_ins₂ hd₂))
          | orL hm' d₁a d₁b =>
            exact orL hm' (cutK (by omega) d₁a (weaken_ins hd₂))
              (cutK (by omega) d₁b (weaken_ins hd₂))
          | impL hm' d₁a d₁b => exact impL hm' ⟨_, d₁a⟩ (cutK (by omega) d₁b (weaken_ins hd₂))
          | impR d₁' =>
            have hd : IntG3Deriv Γ d := cutS (by simp; omega) ha ⟨_, d₁'⟩
            exact cutS (by simp; omega) hd hb
        · exact impL hmΓ ha hb

/-- Admissibility of the cut rule for `IntG3Deriv`: from `Γ ⇒ φ` and `φ :: Γ ⇒ ψ`, conclude
`Γ ⇒ ψ`. -/
theorem cut {Γ : List (IntFormula P)} {φ ψ : IntFormula P}
    (h₁ : IntG3Deriv Γ φ) (h₂ : IntG3Deriv (φ :: Γ) ψ) : IntG3Deriv Γ ψ :=
  let ⟨_, d₁⟩ := h₁
  let ⟨_, d₂⟩ := h₂
  cut_aux (IntFormula.formulaSize φ) le_rfl _ le_rfl d₁ d₂

/-- Admissibility of modus ponens for `IntG3Deriv`. -/
theorem mp {Γ : List (IntFormula P)} {φ ψ : IntFormula P}
    (h₁ : IntG3Deriv Γ (φ.imp ψ)) (h₂ : IntG3Deriv Γ φ) : IntG3Deriv Γ ψ :=
  cut h₁ (impL List.mem_cons_self (h₂.weaken fun _ hx ↦ List.mem_cons_of_mem _ hx)
    (id List.mem_cons_self))

end IntG3Deriv

section Equivalence

variable {P : Type u}

/-- Soundness of cut-free `IntG3DerivN` with respect to intuitionistic Hilbert provability
`IntProvable`. -/
theorem IntProvable.of_intG3DerivN {n : ℕ} {Γ : List (IntFormula P)} {φ : IntFormula P}
    (h : IntG3DerivN n Γ φ) : IntProvable {ψ | ψ ∈ Γ} φ := by
  induction h with
  | ax hp => exact .hyp hp
  | botL hb => exact .mp (.axEFQ _) (.hyp hb)
  | andR _ _ ih₁ ih₂ => exact .and_intro ih₁ ih₂
  | @andL _ Γ a b χ hm _ ih =>
    have hcons : ∀ θ ∈ ({ψ | ψ ∈ a :: b :: Γ} : Set (IntFormula P)), IntProvable {ψ | ψ ∈ Γ} θ := by
      intro θ hθ
      rcases List.mem_cons.mp hθ with rfl | hθ
      · exact .and_elim_left (.hyp hm)
      · rcases List.mem_cons.mp hθ with rfl | hθ
        · exact .and_elim_right (.hyp hm)
        · exact .hyp hθ
    exact ih.of_forall_provable hcons
  | orR₁ _ ih => exact .mp (.axD1 _ _) ih
  | orR₂ _ ih => exact .mp (.axD2 _ _) ih
  | @orL _ Γ a b χ hm _ _ ih₁ ih₂ =>
    have h₁ : IntProvable (insert a {ψ | ψ ∈ Γ}) χ :=
      ih₁.mono fun θ hθ ↦ List.mem_cons.mp hθ |>.elim Or.inl Or.inr
    have h₂ : IntProvable (insert b {ψ | ψ ∈ Γ}) χ :=
      ih₂.mono fun θ hθ ↦ List.mem_cons.mp hθ |>.elim Or.inl Or.inr
    exact .or_elim (IntProvable.insert_iff.mp h₁) (IntProvable.insert_iff.mp h₂) (.hyp hm)
  | impR _ ih =>
    exact IntProvable.insert_iff.mp (ih.mono fun θ hθ ↦ List.mem_cons.mp hθ |>.elim Or.inl Or.inr)
  | @impL _ Γ a b χ hm _ _ ih₁ ih₂ =>
    have hb : IntProvable {ψ | ψ ∈ Γ} b := .mp (.hyp hm) ih₁
    exact ih₂.of_forall_provable fun θ hθ ↦ by
      rcases List.mem_cons.mp hθ with rfl | hθ
      · exact hb
      · exact .hyp hθ

/-- Soundness of cut-free `IntG3Deriv` with respect to `IntProvable`. -/
theorem IntProvable.of_intG3Deriv {Γ : List (IntFormula P)} {φ : IntFormula P}
    (h : IntG3Deriv Γ φ) : IntProvable {ψ | ψ ∈ Γ} φ :=
  let ⟨_, d⟩ := h
  IntProvable.of_intG3DerivN d

/-- Completeness of cut-free `IntG3Deriv` for intuitionistic Hilbert provability `IntProvable`
over finite list contexts. -/
theorem IntG3Deriv.of_intProvable {Γ : List (IntFormula P)} {φ : IntFormula P}
    (h : IntProvable {ψ | ψ ∈ Γ} φ) : IntG3Deriv Γ φ := by
  induction h with
  | hyp hm => exact .id hm
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | axI1 a b =>
    exact .impR (.impR (.id (List.mem_cons_of_mem _ List.mem_cons_self)))
  | axI2 a b c =>
    refine .impR (.impR (.impR ?_))
    have ha : IntG3Deriv (a :: (a.imp b) :: (a.imp (b.imp c)) :: Γ) a := .id List.mem_cons_self
    have hab : IntG3Deriv (a :: (a.imp b) :: (a.imp (b.imp c)) :: Γ) (a.imp b) :=
      .id (List.mem_cons_of_mem _ List.mem_cons_self)
    have habc : IntG3Deriv (a :: (a.imp b) :: (a.imp (b.imp c)) :: Γ) (a.imp (b.imp c)) :=
      .id (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact (habc.mp ha).mp (hab.mp ha)
  | axC1 a b =>
    exact .impR (.andL List.mem_cons_self (.id List.mem_cons_self))
  | axC2 a b =>
    exact .impR (.andL List.mem_cons_self (.id (List.mem_cons_of_mem _ List.mem_cons_self)))
  | axC3 a b =>
    exact .impR (.impR (.andR (.id (List.mem_cons_of_mem _ List.mem_cons_self))
      (.id List.mem_cons_self)))
  | axD1 a b =>
    exact .impR (.orR₁ (.id List.mem_cons_self))
  | axD2 a b =>
    exact .impR (.orR₂ (.id List.mem_cons_self))
  | axD3 a b c =>
    refine .impR (.impR (.impR (.orL List.mem_cons_self ?_ ?_)))
    · exact (IntG3Deriv.id (by simp)).mp (.id List.mem_cons_self)
    · exact (IntG3Deriv.id (by simp)).mp (.id List.mem_cons_self)
  | axEFQ a => exact .impR (.botL List.mem_cons_self)

/-- Deductive equivalence between `IntProvable` on a list context and cut-free `IntG3Deriv`. -/
theorem IntProvable.iff_intG3Deriv {Γ : List (IntFormula P)} {φ : IntFormula P} :
    IntProvable {ψ | ψ ∈ Γ} φ ↔ IntG3Deriv Γ φ :=
  ⟨IntG3Deriv.of_intProvable, IntProvable.of_intG3Deriv⟩

/-- Deductive equivalence between empty-context `IntProvable ∅ φ` and cut-free `IntG3Deriv [] φ`. -/
theorem IntProvable.empty_iff_intG3Deriv {φ : IntFormula P} :
    IntProvable (∅ : Set (IntFormula P)) φ ↔ IntG3Deriv [] φ := by
  have hempty : ({ψ : IntFormula P | ψ ∈ ([] : List (IntFormula P))} : Set (IntFormula P)) = ∅ := by
    ext ψ; simp
  simpa [hempty] using (IntProvable.iff_intG3Deriv (Γ := ([] : List (IntFormula P))) (φ := φ))

end Equivalence

section SanityChecks

/-- Non-vacuity witness: `⊥ → ⊥` has a cut-free `IntG3Deriv` from the empty context. -/
theorem IntG3Deriv.exists_empty {P : Type u} :
    ∃ φ : IntFormula P, IntG3Deriv ([] : List (IntFormula P)) φ :=
  ⟨.top, .impR (.botL List.mem_cons_self)⟩

/-- Consistency sanity check: falsum `⊥` has no cut-free `IntG3Deriv` from the empty context. -/
theorem IntG3Deriv.not_empty_bot {P : Type u} :
    ¬ IntG3Deriv ([] : List (IntFormula P)) (.bot : IntFormula P) := by
  intro h
  exact IntProvable.not_intProvable_empty_bot (IntProvable.empty_iff_intG3Deriv.mpr h)

end SanityChecks

end SequentCalculus

end Papers.arxiv_2503_05360
