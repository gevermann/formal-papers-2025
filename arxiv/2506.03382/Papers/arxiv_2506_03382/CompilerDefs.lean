module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi, "Towards a
   Characterization of Two-way Bijections in a Reversible Computational Model",
   arXiv:2506.03382, https://arxiv.org/abs/2506.03382. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03382.TuringDefs

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Compiler Registers, Alphabet Encodings, Simulation Relations, and Dispatch Combinators

This module defines the register layout, compatible state and tape-alphabet encodings, configuration
simulation relations ($\sigma \approx c$ and $\sigma \cong c$), and structured `IF`-dispatch /
`BodyList` combinators for the Section 3 Turing-machine-to-`ForNo` compiler of Matteo Palazzo and
Luca Roversi (`arXiv:2506.03382`, `Riscrittura_completezza_PTIME.tex:34-52`).

## Main definitions

- `Papers.arxiv_2506_03382.regRgt`, `regLft`, `regQ`, `regP`, `regG`, `regG1`, `regEmpty`,
  `regQStart`, `regAStart`, `regTmp`, `regSeen`: distinct `ℕ` register indices for $\llbracket M_p
  \rrbracket$.
- `Papers.arxiv_2506_03382.stateEnc`, `gammaEnc`, `encodeTape`: encodings of $Q$ and $\Gamma$
  extending an input/output encoding $\llangle \cdot \rrangle : \mathrm{Sym} \simeq
  \mathrm{Fin}\ |\mathrm{Sym}|$ with $\llangle a \rrangle > \llangle b \rrangle$ for all
  $a \in \Gamma \setminus \mathrm{Sym}$ and $b \in \mathrm{Sym}$.
- `Papers.arxiv_2506_03382.Simulates`, `CleanlySimulates`: configuration simulation $\sigma
  \approx c$ and clean simulation $\sigma \cong c$.
- `Papers.arxiv_2506_03382.ifDispatch`, `bodyListRange`: structured selection and loop-body
  combinators over `ForNo` raw terms.

## Main results

- `Papers.arxiv_2506_03382.gammaEnc_embedSigma_val`, `gammaEnc_gt_of_not_mem`,
  `encodeTape_map_embedSigma`: compatibility and ordering properties of `gammaEnc`.
- `Papers.arxiv_2506_03382.eval_ifDispatch_of_lt`, `eval_ifDispatch_of_ne`: exact operational
  reduction of `ifDispatch`.
-/

public section

open Function

namespace Papers.arxiv_2506_03382

attribute [local instance] TuringMachine.qFintype TuringMachine.qDecEq
attribute [local instance] TuringMachine.gFintype TuringMachine.gDecEq

/-! ## 1. Compiler Registers (`Riscrittura_completezza_PTIME.tex:49, 63-95, 105-108`) -/

/-- Right tape register `rgt` (also serving as input and output register). -/
abbrev regRgt : ℕ := 0

/-- Left tape register `lft`. -/
abbrev regLft : ℕ := 1

/-- Control-state register `q`. -/
abbrev regQ : ℕ := 2

/-- Polynomial step-bound register `p`. -/
abbrev regP : ℕ := 3

/-- Simulation garbage register `g`. -/
abbrev regG : ℕ := 4

/-- Blank-removal auxiliary register `g1`. -/
abbrev regG1 : ℕ := 5

/-- Stack-emptiness flag register `empty`. -/
abbrev regEmpty : ℕ := 6

/-- Latched step-start state register `qStart`. -/
abbrev regQStart : ℕ := 7

/-- Latched step-start symbol register `aStart`. -/
abbrev regAStart : ℕ := 8

/-- Scratch register `tmp` used inside `TO(x, y)`. -/
abbrev regTmp : ℕ := 9

/-- Flag register `seen` tracking whether a non-blank right-tape symbol has been encountered in
`REMOVE-BLANKS`. -/
abbrev regSeen : ℕ := 10

/-! ## 2. Compatible Alphabet & State Encodings (`Riscrittura_completezza_PTIME.tex:46-47`) -/

/-- State encoding $\llangle \cdot \rrangle : Q \simeq \{0, \dots, |Q| - 1\}$. -/
noncomputable def stateEnc {Sym : Type*} (M : TuringMachine Sym) :
    M.Q ≃ Fin (Fintype.card M.Q) :=
  Fintype.equivFin M.Q

/-- Finset image of `Sym` inside `M.Γ`. -/
def sigmaFinset {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym) : Finset M.Γ :=
  Finset.univ.map M.embedSigma

private theorem mem_sigmaFinset_iff {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (g : M.Γ) :
    g ∈ sigmaFinset M ↔ ∃ a : Sym, M.embedSigma a = g := by
  simp [sigmaFinset]

private noncomputable def sigmaSubtypeEquiv {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym) :
    Sym ≃ { g : M.Γ // g ∈ sigmaFinset M } :=
  Equiv.ofBijective
    (fun a ↦ ⟨M.embedSigma a, (mem_sigmaFinset_iff M _).mpr ⟨a, rfl⟩⟩)
    ⟨fun _ _ h ↦ M.embedSigma.injective (Subtype.ext_iff.mp h),
     fun ⟨g, hg⟩ ↦ let ⟨a, ha⟩ := (mem_sigmaFinset_iff M g).mp hg; ⟨a, Subtype.ext ha⟩⟩

private def gammaSplitEquiv {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym) :
    M.Γ ≃ { g : M.Γ // g ∈ sigmaFinset M } ⊕ { g : M.Γ // g ∈ (sigmaFinset M)ᶜ } where
  toFun g :=
    if h : g ∈ sigmaFinset M then
      Sum.inl ⟨g, h⟩
    else
      Sum.inr ⟨g, Finset.mem_compl.mpr h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv g := by dsimp only; split_ifs <;> rfl
  right_inv x := by
    rcases x with ⟨g, hg⟩ | ⟨g, hg⟩
    · simp [hg]
    · have hnot : g ∉ sigmaFinset M := Finset.mem_compl.mp hg
      simp [hnot]

private theorem card_sigma_add_compl {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym) :
    Fintype.card Sym + Fintype.card { g : M.Γ // g ∈ (sigmaFinset M)ᶜ } = Fintype.card M.Γ := by
  have hs : (sigmaFinset M).card = Fintype.card Sym := by simp [sigmaFinset]
  have hc : Fintype.card { g : M.Γ // g ∈ (sigmaFinset M)ᶜ } = (sigmaFinset M)ᶜ.card :=
    Fintype.card_coe _
  rw [hc, ← hs]
  exact Finset.card_add_card_compl (sigmaFinset M)

/-- Tape alphabet encoding $\llangle \cdot \rrangle : \Gamma \simeq \{0, \dots, |\Gamma| - 1\}$
extending `enc` on `Sym` so that $\llangle a \rrangle \ge |\mathrm{Sym}| > \llangle b \rrangle$ for
all $a \in \Gamma \setminus \mathrm{Sym}$ and $b \in \mathrm{Sym}$
(`Riscrittura_completezza_PTIME.tex:46-47`). -/
noncomputable def gammaEnc {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) : M.Γ ≃ Fin (Fintype.card M.Γ) :=
  (gammaSplitEquiv M).trans
    (((Equiv.sumCongr ((sigmaSubtypeEquiv M).symm.trans enc) (Fintype.equivFin _)).trans
      finSumFinEquiv).trans (finCongr (card_sigma_add_compl M)))

/-- `gammaEnc M enc` agrees with `enc` on embedded input/output symbols. -/
@[simp]
theorem gammaEnc_embedSigma_val {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) (a : Sym) :
    (gammaEnc M enc (M.embedSigma a)).val = (enc a).val := by
  have hmem : M.embedSigma a ∈ sigmaFinset M := (mem_sigmaFinset_iff M _).mpr ⟨a, rfl⟩
  have hsub : (sigmaSubtypeEquiv M).symm ⟨M.embedSigma a, hmem⟩ = a :=
    (sigmaSubtypeEquiv M).symm_apply_apply a
  simp [gammaEnc, gammaSplitEquiv, hmem, hsub]

/-- Every symbol $g \in \Gamma \setminus \mathrm{Sym}$ receives code $\ge |\mathrm{Sym}|$. -/
theorem card_le_gammaEnc_of_not_mem {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) {g : M.Γ} (hg : ∀ a : Sym, M.embedSigma a ≠ g) :
    Fintype.card Sym ≤ (gammaEnc M enc g).val := by
  have hnot : g ∉ sigmaFinset M := by
    rw [mem_sigmaFinset_iff]
    rintro ⟨a, ha⟩
    exact hg a ha
  simp [gammaEnc, gammaSplitEquiv, hnot]

/-- Ordering constraint (ii) of `Riscrittura_completezza_PTIME.tex:47`: every symbol in
$\Gamma \setminus \mathrm{Sym}$ has strictly larger code than every symbol in $\mathrm{Sym}$. -/
theorem gammaEnc_gt_of_not_mem {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) {g : M.Γ} (hg : ∀ a : Sym, M.embedSigma a ≠ g) (b : Sym) :
    (gammaEnc M enc (M.embedSigma b)).val < (gammaEnc M enc g).val := by
  rw [gammaEnc_embedSigma_val]
  exact (enc b).isLt.trans_le (card_le_gammaEnc_of_not_mem M enc hg)

/-- Encode a tape word $u \in \Gamma^*$ as a stack of natural numbers via `gammaEnc M enc`. -/
@[expose]
noncomputable def encodeTape {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) (u : List M.Γ) : Stack :=
  u.map (fun g ↦ (gammaEnc M enc g).val)

@[simp]
theorem encodeTape_nil {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym) (enc : Encoding Sym) :
    encodeTape M enc [] = [] := by
  rfl

@[simp]
theorem encodeTape_cons {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym) (enc : Encoding Sym)
    (g : M.Γ) (u : List M.Γ) :
    encodeTape M enc (g :: u) = (gammaEnc M enc g).val :: encodeTape M enc u := by
  rfl

@[simp]
theorem encodeTape_append {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym) (enc : Encoding Sym)
    (u v : List M.Γ) :
    encodeTape M enc (u ++ v) = encodeTape M enc u ++ encodeTape M enc v := by
  exact List.map_append

@[simp]
theorem encodeTape_replicate {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) (k : ℕ) (g : M.Γ) :
    encodeTape M enc (List.replicate k g) = List.replicate k (gammaEnc M enc g).val := by
  exact List.map_replicate

/-- On embedded words over `Sym`, `encodeTape M enc` coincides with `encodeWord enc`. -/
@[simp]
theorem encodeTape_map_embedSigma {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) (w : List Sym) :
    encodeTape M enc (w.map M.embedSigma) = encodeWord enc w := by
  induction w with
  | nil => rfl
  | cons a tl ih => simp [ih]

/-- `List.getLast?` commutes with `encodeTape M enc`. -/
theorem getLast?_encodeTape {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) (u : List M.Γ) :
    (encodeTape M enc u).getLast? = u.getLast?.map (fun g ↦ (gammaEnc M enc g).val) := by
  simp [encodeTape, List.getLast?_map]

theorem mem_encodeTape_lt {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym) (enc : Encoding Sym)
    {u : List M.Γ} {i : ℕ} (hi : i ∈ encodeTape M enc u) :
    i < Fintype.card M.Γ := by
  simp only [encodeTape, List.mem_map] at hi
  rcases hi with ⟨g, _, rfl⟩
  exact (gammaEnc M enc g).isLt

/-! ## 3. Configuration Simulation Relations $\sigma \approx c$ and $\sigma \cong c$
(`Riscrittura_completezza_PTIME.tex:49`) -/

/-- State `σ` *simulates* configuration `c` ($\sigma \approx c$,
`Riscrittura_completezza_PTIME.tex:49`) iff `σ` is sound, `σ(lft) = ⟪c.u⟫`,
`head?(σ(q)) = some ⟪c.q⟫`, and `σ(rgt) = ⟪c.v⟫ ++ bs` for a possibly empty stack `bs` of
`⟪blank⟫`. -/
@[expose]
def Simulates {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym) (enc : Encoding Sym)
    (σ : State ℕ) (c : TMCfg M) : Prop :=
  σ.IsSound ∧
    σ.1 regLft = encodeTape M enc c.u ∧
    (σ.1 regQ).head? = some (stateEnc M c.q).val ∧
    ∃ k : ℕ, σ.1 regRgt = encodeTape M enc c.v ++ List.replicate k (gammaEnc M enc M.blank).val

/-- State `σ` *cleanly simulates* configuration `c` ($\sigma \cong c$,
`Riscrittura_completezza_PTIME.tex:49`) iff `σ` is sound, `σ(lft) = ⟪c.u⟫`,
`head?(σ(q)) = some ⟪c.q⟫`, and `σ(rgt) = ⟪c.v⟫` with no trailing `⟪blank⟫` symbols. -/
@[expose]
def CleanlySimulates {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym) (enc : Encoding Sym)
    (σ : State ℕ) (c : TMCfg M) : Prop :=
  σ.IsSound ∧
    σ.1 regLft = encodeTape M enc c.u ∧
    (σ.1 regQ).head? = some (stateEnc M c.q).val ∧
    σ.1 regRgt = encodeTape M enc c.v

/-- Clean simulation implies simulation (with `k = 0` trailing blanks). -/
theorem CleanlySimulates.simulates {Sym : Type*} [Fintype Sym] {M : TuringMachine Sym}
    {enc : Encoding Sym} {σ : State ℕ} {c : TMCfg M}
    (h : CleanlySimulates M enc σ c) : Simulates M enc σ c :=
  ⟨h.1, h.2.1, h.2.2.1, 0, by simp [h.2.2.2]⟩

/-! ## 4. Structured `IF`-Dispatch and `BodyList` Combinators -/

/-- Sequential dispatch `IF x = 0 {f 0}; ...; IF x = (N - 1) {f (N - 1)}`. -/
@[expose]
def ifDispatch (x : ℕ) : ℕ → (ℕ → RawTerm ℕ) → RawTerm ℕ
  | 0, _ => .skip
  | n + 1, f => .seq (ifDispatch x n f) (.ifEq x n (f n))

theorem ifDispatch_isSafe (x N : ℕ) (f : ℕ → RawTerm ℕ)
    (hf : ∀ i < N, (f i).IsSafe) :
    (ifDispatch x N f).IsSafe := by
  induction N with
  | zero => trivial
  | succ n ih => exact ⟨ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)), hf n (Nat.lt_succ_self n)⟩

theorem ifDispatch_not_writes (x N y : ℕ) (f : ℕ → RawTerm ℕ)
    (hf : ∀ i < N, ¬ (f i).writes y) :
    ¬ (ifDispatch x N f).writes y := by
  induction N with
  | zero => exact id
  | succ n ih =>
    exact not_or.mpr ⟨ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)), hf n (Nat.lt_succ_self n)⟩

theorem ifDispatch_provisoReadOnlyLead (x N : ℕ) (f : ℕ → RawTerm ℕ)
    (hro : ∀ i < N, ¬ (f i).writes x)
    (hp : ∀ i < N, (f i).ProvisoReadOnlyLead) :
    (ifDispatch x N f).ProvisoReadOnlyLead := by
  induction N with
  | zero => trivial
  | succ n ih =>
    exact ⟨ih (fun i hi ↦ hro i (Nat.lt_succ_of_lt hi))
              (fun i hi ↦ hp i (Nat.lt_succ_of_lt hi)),
           hro n (Nat.lt_succ_self n),
           hp n (Nat.lt_succ_self n)⟩

theorem ifDispatch_leadsOnlyIn (x N : ℕ) (vars : List ℕ) (f : ℕ → RawTerm ℕ)
    (hf : ∀ i < N, (f i).LeadsOnlyIn vars) :
    (ifDispatch x N f).LeadsOnlyIn vars := by
  induction N with
  | zero => trivial
  | succ n ih => exact ⟨ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)), hf n (Nat.lt_succ_self n)⟩

theorem eval_ifDispatch_of_ne (x N : ℕ) (f : ℕ → RawTerm ℕ) (φ : Store ℕ) (c : ℕ)
    (hne : ∀ i < N, (φ x).head? ≠ some i) :
    eval (ifDispatch x N f) (φ, c) = (φ, c) := by
  induction N with
  | zero => simp [ifDispatch]
  | succ n ih =>
    rw [ifDispatch, eval_seq, ih (fun i hi ↦ hne i (Nat.lt_succ_of_lt hi)), eval_ifEq]
    have hn : (φ x).head? ≠ some n := hne n (Nat.lt_succ_self n)
    simp [hn]

theorem eval_ifDispatch_of_lt (x N : ℕ) (f : ℕ → RawTerm ℕ) (φ : Store ℕ) (c : ℕ)
    {k : ℕ} (hk : k < N) (hx : (φ x).head? = some k) (hro : ¬ (f k).writes x) :
    eval (ifDispatch x N f) (φ, c) = eval (f k) (φ, c) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [ifDispatch, eval_seq, ih hlt]
      rcases e : eval (f k) (φ, c) with ⟨φ', c'⟩
      have hx' : φ' x = φ x := by
        have := eval_readOnly (f k) hro (φ, c)
        simpa [e] using this
      have hne : (φ' x).head? ≠ some n := by
        rw [hx', hx]
        intro hEq
        injection hEq with hkn
        omega
      simp [eval_ifEq, hne]
    · rw [ifDispatch, eval_seq,
        eval_ifDispatch_of_ne x k f φ c (fun i hi hEq ↦ by
          rw [hx] at hEq
          injection hEq with hik
          omega)]
      simp [eval_ifEq, hx]

/-- Build a `BodyList` `[f 0, f 1, ..., f (N - 1), d]` with default body `d` at indices `≥ N`. -/
@[expose]
def bodyListRange : ℕ → (ℕ → RawTerm ℕ) → RawTerm ℕ → BodyList ℕ
  | 0, _, d => .single d
  | n + 1, f, d => .cons (f 0) (bodyListRange n (fun i ↦ f (i + 1)) d)

theorem bodyListRange_select_of_lt :
    (N : ℕ) → (f : ℕ → RawTerm ℕ) → (d : RawTerm ℕ) → {i : ℕ} → i < N →
      (bodyListRange N f d).select i = f i
  | 0, _, _, _, hi => by omega
  | _ + 1, _, _, 0, _ => rfl
  | n + 1, f, d, j + 1, hi =>
      bodyListRange_select_of_lt n (fun k ↦ f (k + 1)) d (Nat.lt_of_succ_lt_succ hi)

theorem bodyListRange_select_of_ge :
    (N : ℕ) → (f : ℕ → RawTerm ℕ) → (d : RawTerm ℕ) → {i : ℕ} → N ≤ i →
      (bodyListRange N f d).select i = d
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, 0, hi => by omega
  | n + 1, f, d, j + 1, hi =>
      bodyListRange_select_of_ge n (fun k ↦ f (k + 1)) d (Nat.le_of_succ_le_succ hi)

theorem bodyListRange_isSafe :
    (N : ℕ) → (f : ℕ → RawTerm ℕ) → (d : RawTerm ℕ) →
      (∀ i < N, (f i).IsSafe) → d.IsSafe → (bodyListRange N f d).IsSafe
  | 0, _, _, _, hd => hd
  | n + 1, f, d, hf, hd =>
      ⟨hf 0 (Nat.zero_lt_succ n),
       bodyListRange_isSafe n (fun i ↦ f (i + 1)) d
         (fun i hi ↦ hf (i + 1) (Nat.succ_lt_succ hi)) hd⟩

theorem bodyListRange_not_writes :
    (N : ℕ) → (y : ℕ) → (f : ℕ → RawTerm ℕ) → (d : RawTerm ℕ) →
      (∀ i < N, ¬ (f i).writes y) → ¬ d.writes y → ¬ (bodyListRange N f d).writes y
  | 0, _, _, _, _, hd => hd
  | n + 1, y, f, d, hf, hd =>
      not_or.mpr ⟨hf 0 (Nat.zero_lt_succ n),
        bodyListRange_not_writes n y (fun i ↦ f (i + 1)) d
          (fun i hi ↦ hf (i + 1) (Nat.succ_lt_succ hi)) hd⟩

theorem bodyListRange_provisoReadOnlyLead :
    (N : ℕ) → (f : ℕ → RawTerm ℕ) → (d : RawTerm ℕ) →
      (∀ i < N, (f i).ProvisoReadOnlyLead) → d.ProvisoReadOnlyLead →
      (bodyListRange N f d).ProvisoReadOnlyLead
  | 0, _, _, _, hd => hd
  | n + 1, f, d, hf, hd =>
      ⟨hf 0 (Nat.zero_lt_succ n),
       bodyListRange_provisoReadOnlyLead n (fun i ↦ f (i + 1)) d
         (fun i hi ↦ hf (i + 1) (Nat.succ_lt_succ hi)) hd⟩

theorem bodyListRange_leadsOnlyIn :
    (N : ℕ) → (vars : List ℕ) → (f : ℕ → RawTerm ℕ) → (d : RawTerm ℕ) →
      (∀ i < N, (f i).LeadsOnlyIn vars) → d.LeadsOnlyIn vars →
      (bodyListRange N f d).LeadsOnlyIn vars
  | 0, _, _, _, _, hd => hd
  | n + 1, vars, f, d, hf, hd =>
      ⟨hf 0 (Nat.zero_lt_succ n),
       bodyListRange_leadsOnlyIn n vars (fun i ↦ f (i + 1)) d
         (fun i hi ↦ hf (i + 1) (Nat.succ_lt_succ hi)) hd⟩

end Papers.arxiv_2506_03382
