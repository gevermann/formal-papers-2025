module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Zhuorui Li, "Solving exact
   and noisy rank-one tensor completion with semidefinite programming", arXiv:2511.06062,
   https://arxiv.org/abs/2511.06062v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06062.UniqueRecovery
public import Mathlib.Data.List.TFAE

/-!
# Combinatorial Propagation Hierarchy, Separation Witnesses, and Matrix Graph Equivalence
Forward propagation hierarchy ($\mathrm{A} \Rightarrow \mathrm{SR} \Rightarrow \mathrm{S}
\Rightarrow \mathrm{GS} \Rightarrow \text{Unique Recovery}$), $d = 3$ witnesses and `[6]^3`
disproof/repair, strictness for $d \ge 3$, and $d = 2$ `maskBipartiteGraph` equivalence.

## Main declarations
* `IsSquare.isGeneralizedSquare`, `SatisfiesAProp.satisfiesSRProp`,
  `SatisfiesSRProp.satisfiesSProp`, `SatisfiesSProp.satisfiesGSProp`,
  `SatisfiesGSProp.satisfiesUniqueRecovery`, `propagation_implication_chain`.
* `example2Mask`, `example3PrintedMask`, `not_satisfiesUniqueRecovery_example3PrintedMask`,
  `example3RepairedMask`, `satisfiesUniqueRecovery_example3RepairedMask`,
  `not_satisfiesGSProp_example3RepairedMask`, `example4MaskProp`, `example8Mask`.
* `propagation_strict_for_ge_three`, `matrix_propagation_tfae`.

## Source correspondence
Section 3, Examples
`\label{eg:GSholds}`–`\label{eg:Afails}`, Theorem `\label{thm:condition_equivalence}`,
Proposition `\label{matrix_condition_equivalence}`, Appendix A.1.

## Formalization notes
Example `\label{eg:GSfails}` (`main.tex:492-500`, `arXiv:2511.06062v1`) has 6 entries summing to
`0` over $\mathbb{F}_2$, giving rank $15 < 16$ (`not_satisfiesUniqueRecovery_example3PrintedMask`).
Replacing `(4,1,2),(3,4,2)` by `(4,4,2),(6,1,2)` (`example3RepairedMask`) restores rank `16`.
-/
public section
namespace Papers.arxiv_2511_06062
open Matrix SimpleGraph
open scoped BigOperators

/-! ### 1. Forward chain of propagation implications -/
section Chain
variable {d : ℕ} {n : Fin d → ℕ}
private lemma rowF2 (Ω : Finset (TensorGrid n)) (α : Ω) :
    (indicatorMatrixF2 Ω).row α = indicatorVecF2 α.1 := funext fun _ ↦ by simp [Matrix.row_apply]
private lemma indF2_eq_of_isGS {α₁ α₂ α₃ γ : TensorGrid n} (h : IsGeneralizedSquare α₁ α₂ α₃ γ) :
    indicatorVecF2 γ = indicatorVecF2 α₁ + indicatorVecF2 α₂ + indicatorVecF2 α₃ := funext fun c ↦
  (by decide : ∀ a b c d : ZMod 2, a + b + c + d = 0 → d = a + b + c) _ _ _ _
    (congr_fun (isGeneralizedSquare_iff.mp h).2 c)
/-- Every square `{α₁, α₂ ; α₃, α₄}` on a tensor grid is also a generalized square. -/
theorem IsSquare.isGeneralizedSquare {α₁ α₂ α₃ α₄ : TensorGrid n} (h : IsSquare α₁ α₂ α₃ α₄) :
    IsGeneralizedSquare α₁ α₂ α₃ α₄ := isGeneralizedSquare_iff.mpr ⟨(isSquare_iff.mp h).1,
  funext fun c ↦ by
    have h2 : ∀ a b : ZMod 2, a + b + a + b = 0 ∧ a + b + b + a = 0 := by decide
    rcases h.coord_eq_or_eq c.1 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;> simp [h1, h2', h2]⟩
/-- Every index in $\mathcal{P}_{SR}(\Omega)$ also belongs to $\mathcal{P}_S(\Omega)$. -/
theorem InSRProp.inSProp {Ω : Finset (TensorGrid n)} {β : TensorGrid n} (h : InSRProp Ω β) :
    InSProp Ω β := InSRProp.recOn h .base fun hsq ha hb _ ih ↦ .step hsq (.base ha) ih (.base hb)
/-- Square-restricted propagation implies square propagation. -/
theorem SatisfiesSRProp.satisfiesSProp {Ω : Finset (TensorGrid n)} (h : SatisfiesSRProp Ω) :
    SatisfiesSProp Ω := satisfiesSProp_iff.mpr fun β ↦ (satisfiesSRProp_iff.mp h β).inSProp
/-- Every index in $\mathcal{P}_S(\Omega)$ also belongs to $\mathcal{P}_{GS}(\Omega)$. -/
theorem InSProp.inGSProp {Ω : Finset (TensorGrid n)} {β : TensorGrid n} (h : InSProp Ω β) :
    InGSProp Ω β := InSProp.recOn h .base fun hsq _ _ _ ↦ .step hsq.isGeneralizedSquare
/-- Square propagation implies generalized-square propagation. -/
theorem SatisfiesSProp.satisfiesGSProp {Ω : Finset (TensorGrid n)} (h : SatisfiesSProp Ω) :
    SatisfiesGSProp Ω := satisfiesGSProp_iff.mpr fun β ↦ (satisfiesSProp_iff.mp h β).inGSProp
/-- Every index in $\mathcal{P}_{GS}(\Omega)$ has indicator vector in the row span of `Ω`. -/
theorem indicatorVecF2_mem_span_of_inGSProp {Ω : Finset (TensorGrid n)} {β : TensorGrid n}
    (h : InGSProp Ω β) : indicatorVecF2 β ∈ Submodule.span (ZMod 2)
      (Set.range (indicatorMatrixF2 Ω).row) := InGSProp.recOn h
  (fun hα ↦ Submodule.subset_span ⟨⟨_, hα⟩, rowF2 Ω ⟨_, hα⟩⟩)
  fun hsq _ _ _ ih₁ ih₂ ih₃ ↦ (indF2_eq_of_isGS hsq) ▸ add_mem (add_mem ih₁ ih₂) ih₃
private lemma span_row_le_univ (Ω : Finset (TensorGrid n)) : Submodule.span (ZMod 2)
    (Set.range (indicatorMatrixF2 Ω).row) ≤ Submodule.span (ZMod 2) (Set.range
      (indicatorMatrixF2 (Finset.univ : Finset _)).row) := Submodule.span_le.mpr fun _ ⟨α, hα⟩ ↦
  hα ▸ (rowF2 Ω α).symm ▸ (rowF2 _ ⟨α.1, Finset.mem_univ _⟩) ▸ Submodule.subset_span ⟨_, rfl⟩
private lemma ur_of_span (hd : 0 < d) (hn : ∀ k, 0 < n k) {Ω : Finset (TensorGrid n)} (hsp : ∀ β,
    indicatorVecF2 β ∈ Submodule.span (ZMod 2) (Set.range (indicatorMatrixF2 Ω).row)) :
    SatisfiesUniqueRecovery Ω := by
  have hEq := le_antisymm (span_row_le_univ Ω)
    (Submodule.span_le.mpr fun _ ⟨β, hβ⟩ ↦ hβ ▸ (rowF2 _ β).symm ▸ hsp β.1)
  rw [satisfiesUniqueRecovery_iff_rank_indicatorMatrixF2 hd hn, Matrix.rank_eq_finrank_span_row,
    hEq, ← Matrix.rank_eq_finrank_span_row]; exact rank_indicatorMatrixF2_univ hd hn
/-- Generalized-square propagation implies unique recovery for positive mode sizes. -/
theorem SatisfiesGSProp.satisfiesUniqueRecovery (hd : 0 < d) (hn : ∀ k : Fin d, 0 < n k)
    {Ω : Finset (TensorGrid n)} (h : SatisfiesGSProp Ω) : SatisfiesUniqueRecovery Ω :=
  ur_of_span hd hn fun β ↦ indicatorVecF2_mem_span_of_inGSProp (satisfiesGSProp_iff.mp h β)
private lemma isSq_off [DecidableEq (Fin d)] {α₁ α₂ δ : TensorGrid n} {j : Fin d}
    (hj : α₁ j ≠ α₂ j) (hoff : ∀ m ≠ j, α₁ m = α₂ m) (hδj : δ j = α₂ j) (hδne : δ ≠ α₂) :
    IsSquare α₁ δ α₂ (Function.update δ j (α₁ j)) := by
  have ⟨m₀, hm₀⟩ : ∃ m₀ ≠ j, δ m₀ ≠ α₂ m₀ := by_contra fun h ↦ hδne <| funext fun m ↦
    if hm : m = j then hm ▸ hδj else not_not.mp fun hne ↦ h ⟨m, hm, hne⟩
  refine isSquare_iff.mpr ⟨?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      not_false_eq_true, and_self, and_true, not_or]
    exact ⟨⟨fun h ↦ hj (congr_fun h j |>.trans hδj), fun h ↦ hj (congr_fun h j), fun h ↦
      hm₀.2 <| by simpa [hm₀.1, hoff m₀ hm₀.1] using (congr_fun h m₀).symm⟩, ⟨hδne, fun h ↦ hj
        (by simpa [hδj] using (congr_fun h j).symm)⟩,
      fun h ↦ hj (by simpa using (congr_fun h j).symm)⟩
  all_goals rcases eq_or_ne m j with rfl | hmj <;> simp [*, max_comm, min_comm]
/-- Axes propagation implies square-restricted propagation for positive mode sizes. -/
theorem SatisfiesAProp.satisfiesSRProp (hd : 0 < d) (hn : ∀ k : Fin d, 0 < n k)
    {Ω : Finset (TensorGrid n)} (h : SatisfiesAProp Ω) : SatisfiesSRProp Ω := by
  classical
  obtain ⟨p, seq, hseqΩ, hconn, hcov⟩ := satisfiesAProp_iff.mp h
  have hp : 0 < p := (coversCoordinates_iff.mp hcov ⟨0, hd⟩ ⟨0, hn ⟨0, hd⟩⟩).choose.pos
  have hbox : ∀ r < p, ∀ β, (∀ m, ∃ k : Fin p, k.1 ≤ r ∧ seq k m = β m) → InSRProp Ω β := by
    intro r; induction r with
    | zero =>
      intro hr β hβ
      have hbeq : β = seq ⟨0, hr⟩ := funext fun m ↦
        let ⟨k, hk, hm⟩ := hβ m
        hm.symm.trans ((Fin.ext (Nat.eq_zero_of_le_zero hk) : k = ⟨0, hr⟩) ▸ rfl)
      exact hbeq ▸ InSRProp.base (hseqΩ ⟨0, hr⟩)
    | succ r ih =>
      intro hr γ hγ; let k : Fin p := ⟨r + 1, hr⟩
      obtain ⟨i, hik, hsh⟩ := isStronglyConnectedSeq_iff.mp hconn k (Nat.succ_pos r)
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (Finset.univ.filter fun m : Fin d ↦
          seq k m = seq i m)ᶜ.card = 1 by
        rw [Finset.card_compl, Fintype.card_fin, sharesAllButOneCoord_iff.mp hsh]; omega)
      have hoff : ∀ m ≠ j, seq k m = seq i m := fun m h ↦
        not_not.mp fun hn ↦ h <| by simpa [← Finset.mem_singleton, ← hj] using hn
      have hne : seq k j ≠ seq i j := by
        simpa [← Finset.mem_singleton, ← hj] using Finset.mem_singleton_self j
      have hγo : ∀ m ≠ j, ∃ t : Fin p, t.1 ≤ r ∧ seq t m = γ m := fun m hm' ↦
        let ⟨t, ht, tm⟩ := hγ m; (Nat.lt_or_eq_of_le ht).elim (⟨t, Nat.lt_succ_iff.mp ·, tm⟩)
          fun he ↦ ⟨i, Nat.lt_succ_iff.mp hik, (hoff m hm').symm.trans ((Fin.ext he : t = k) ▸ tm)⟩
      obtain ⟨tj, htj, htjm⟩ := hγ j; rcases Nat.lt_or_eq_of_le htj with hlt | heq
      · exact ih (Nat.lt_of_succ_lt hr) γ fun m ↦
          if hm' : m = j then hm' ▸ ⟨tj, Nat.lt_succ_iff.mp hlt, htjm⟩ else hγo m hm'
      · by_cases hγ_eq : γ = seq k; · exact hγ_eq ▸ .base (hseqΩ k)
        let δ := Function.update γ j (seq i j); have hk' : tj = k := Fin.ext heq
        refine .step ((funext fun m ↦ by rcases eq_or_ne m j with rfl | hm' <;>
            simp [δ, *, hk' ▸ htjm] : Function.update δ j (seq k j) = γ) ▸
            isSq_off hne hoff (by simp [δ]) fun he ↦ hγ_eq <| funext fun m ↦ by
              rcases eq_or_ne m j with rfl | hm'
              exacts [(hk' ▸ htjm).symm, by simpa [δ, hm', hoff m hm'] using congr_fun he m])
          (hseqΩ k) (hseqΩ i) (ih (Nat.lt_of_succ_lt hr) δ fun m ↦ (eq_or_ne m j).elim
            (· ▸ ⟨i, Nat.lt_succ_iff.mp hik, by simp [δ]⟩) fun hm' ↦
              let ⟨t, ht, htm⟩ := hγo m hm'; ⟨t, ht, by simp [δ, hm', htm]⟩)
  exact satisfiesSRProp_iff.mpr fun β ↦ hbox (p - 1) (Nat.sub_lt hp one_pos) β fun m ↦
    let ⟨k, hk⟩ := coversCoordinates_iff.mp hcov m (β m); ⟨k, Nat.le_pred_of_lt k.2, hk⟩
/-- Complete four-step forward propagation hierarchy for positive tensor order and mode sizes. -/
theorem propagation_implication_chain (hd : 0 < d) (hn : ∀ k : Fin d, 0 < n k)
    (Ω : Finset (TensorGrid n)) :
    (SatisfiesAProp Ω → SatisfiesSRProp Ω) ∧ (SatisfiesSRProp Ω → SatisfiesSProp Ω) ∧
      (SatisfiesSProp Ω → SatisfiesGSProp Ω) ∧ (SatisfiesGSProp Ω → SatisfiesUniqueRecovery Ω) :=
  ⟨SatisfiesAProp.satisfiesSRProp hd hn, SatisfiesSRProp.satisfiesSProp,
    SatisfiesSProp.satisfiesGSProp, SatisfiesGSProp.satisfiesUniqueRecovery hd hn⟩
end Chain

/-! ### 2. Concrete three-mode propagation masks and `[6] × [6] × [6]` disproof and repair -/
private abbrev T3 (a b c : ℕ) := Fin a × Fin b × Fin c
private abbrev Step3 (a b c : ℕ) := T3 a b c × T3 a b c × T3 a b c × T3 a b c
section T3H
variable {a b c : ℕ}
private def t3 (x : T3 a b c) : TensorGrid ![a, b, c] := tensorTriple x.1 x.2.1 x.2.2
private def t3i (α : TensorGrid ![a, b, c]) : T3 a b c := (α 0, α 1, α 2)
private def t3c (x : T3 a b c) : Fin 3 → ℕ | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2
private lemma t3_t3i (α : TensorGrid ![a, b, c]) : t3 (t3i α) = α := tensorTriple_eta α
private lemma t3i_t3 (x : T3 a b c) : t3i (t3 x) = x := Prod.ext (tensorTriple_zero ..)
  (Prod.ext (tensorTriple_one (n := ![a, b, c]) x.1 x.2.1 x.2.2) (tensorTriple_two ..))
private lemma t3_val (x : T3 a b c) : ∀ m : Fin 3, (t3 x m).1 = t3c x m
  | 0 => congr_arg Fin.val (tensorTriple_zero ..)
  | 1 => congr_arg Fin.val (tensorTriple_one (n := ![a, b, c]) x.1 x.2.1 x.2.2)
  | 2 => congr_arg Fin.val (tensorTriple_two ..)
private lemma t3_inj : Function.Injective (@t3 a b c) := fun _ _ h ↦
  let h' := tensorTriple_inj.mp h; Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2)
private lemma t3_eq (x : T3 a b c) (i : Fin a) (j : Fin b) (k : Fin c) :
    t3 x = tensorTriple (n := ![a, b, c]) i j k ↔ x = (i, j, k) := ⟨(t3_inj ·), (· ▸ rfl)⟩
private def nd4 {α : Type*} [BEq α] (u v w z : α) : Bool :=
  u != v && u != w && u != z && v != w && v != z && w != z
private def chkSq (x₁ x₂ x₃ x₄ : T3 a b c) : Bool := nd4 x₁ x₂ x₃ x₄ &&
  (List.finRange 3).all fun m ↦ max (t3c x₁ m) (t3c x₂ m) == max (t3c x₃ m) (t3c x₄ m) &&
    min (t3c x₁ m) (t3c x₂ m) == min (t3c x₃ m) (t3c x₄ m)
private def chkGS (x₁ x₂ x₃ x₄ : T3 a b c) : Bool := nd4 x₁ x₂ x₃ x₄ &&
  (List.finRange 3).all fun m ↦ let (u, v, w, z) := (t3c x₁ m, t3c x₂ m, t3c x₃ m, t3c x₄ m)
    (u == v && w == z) || (u == w && v == z) || (u == z && v == w)
private lemma nd4_t3 {x₁ x₂ x₃ x₄ : T3 a b c} (h : nd4 x₁ x₂ x₃ x₄ = true) :
    [t3 x₁, t3 x₂, t3 x₃, t3 x₄].Nodup := by
  simp only [nd4, Bool.and_eq_true, bne_iff_ne, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, or_false, not_false_eq_true, and_self, and_true, not_or] at h ⊢
  exact ⟨⟨t3_inj.ne h.1.1.1.1.1, t3_inj.ne h.1.1.1.1.2, t3_inj.ne h.1.1.1.2⟩,
    ⟨t3_inj.ne h.1.1.2, t3_inj.ne h.1.2⟩, t3_inj.ne h.2⟩
private lemma sq_chk {x₁ x₂ x₃ x₄ : T3 a b c} (h : chkSq x₁ x₂ x₃ x₄ = true) :
    IsSquare (t3 x₁) (t3 x₂) (t3 x₃) (t3 x₄) := by
  simp only [chkSq, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, beq_iff_eq] at h
  have hM : ∀ {k} (u v : Fin k), (max u v).1 = max u.1 v.1 := fun _ _ ↦ by
    simp only [max_def, Fin.le_def]; split_ifs <;> rfl
  have hm : ∀ {k} (u v : Fin k), (min u v).1 = min u.1 v.1 := fun _ _ ↦ by
    simp only [min_def, Fin.le_def]; split_ifs <;> rfl
  exact isSquare_iff.mpr ⟨nd4_t3 h.1,
    fun m ↦ Fin.ext <| by simpa [hM, t3_val] using (h.2 m trivial).1,
    fun m ↦ Fin.ext <| by simpa [hm, t3_val] using (h.2 m trivial).2⟩
private lemma gs_chk {x₁ x₂ x₃ x₄ : T3 a b c} (h : chkGS x₁ x₂ x₃ x₄ = true) :
    IsGeneralizedSquare (t3 x₁) (t3 x₂) (t3 x₃) (t3 x₄) := by
  simp only [chkGS, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    beq_iff_eq] at h
  refine isGeneralizedSquare_iff.mpr ⟨nd4_t3 h.1, funext fun ⟨m, v⟩ ↦ ?_⟩
  simp only [Pi.add_apply, Pi.zero_apply, indicatorVecF2_apply, Fin.ext_iff, t3_val]
  rcases h.2 m trivial with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> simp only [h1, h2] <;>
    split_ifs <;> decide
private def fold3 (p : List (T3 a b c) → Step3 a b c → Bool) (st : List (Step3 a b c))
    (acc : List (T3 a b c)) := st.foldl (fun s t ↦ if p s t then t.2.2.2 :: s else s) acc
private lemma in_fold3 {P : TensorGrid ![a, b, c] → Prop}
    {p : List (T3 a b c) → Step3 a b c → Bool}
    (hs : ∀ s t, (∀ x ∈ s, P (t3 x)) → p s t = true → P (t3 t.2.2.2)) :
    ∀ (st : List (Step3 a b c)) acc, (∀ x ∈ acc, P (t3 x)) → ∀ x ∈ fold3 p st acc, P (t3 x)
  | [], _, h, _, hx => h _ hx
  | _ :: r, _, h, _, hx => in_fold3 hs r _ (fun y hy ↦ by
      dsimp only at hy; split_ifs at hy with hc
      exacts [(List.mem_cons.mp hy).elim (· ▸ hs _ _ h hc) (h y), h y hy]) _ hx
private def srP (L s : List (T3 a b c)) (t : Step3 a b c) : Bool :=
  t.1 ∈ L && t.2.1 ∈ L && t.2.2.1 ∈ s && chkSq t.1 t.2.2.1 t.2.1 t.2.2.2
private lemma inSR_fold3 {Ω : Finset (TensorGrid ![a, b, c])} {L : List (T3 a b c)}
    (hL : ∀ x ∈ L, t3 x ∈ Ω) (st : List (Step3 a b c)) :
    ∀ x ∈ fold3 (srP L) st L, InSRProp Ω (t3 x) := in_fold3 (fun _ _ hs hc ↦ by
  simp only [srP, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact .step (sq_chk hc.2) (hL _ hc.1.1.1) (hL _ hc.1.1.2) (hs _ hc.1.2))
  st L fun _ hx ↦ .base (hL _ hx)
end T3H

/-- Six-observation mask on `![3, 3, 2]` separating GS-propagation from square propagation. -/
def example2Mask : Finset (TensorGrid ![3, 3, 2]) :=
  let t : Fin 3 → Fin 3 → Fin 2 → TensorGrid ![3, 3, 2] := fun i j k ↦ tensorTriple i j k
  {t 0 0 0, t 0 1 1, t 1 0 1, t 2 1 0, t 1 2 0, t 2 2 1}
private def ex2L : List (T3 3 3 2) := [(0,0,0),(0,1,1),(1,0,1),(2,1,0),(1,2,0),(2,2,1)]
private lemma mem_ex2 {α : TensorGrid ![3, 3, 2]} : α ∈ example2Mask ↔ t3i α ∈ ex2L := by
  nth_rw 1 [← t3_t3i α]; simp [example2Mask, ex2L, t3_eq]
/-- The six-observation mask `example2Mask` on `![3, 3, 2]` satisfies GS-propagation. -/
theorem satisfiesGSProp_example2Mask : SatisfiesGSProp example2Mask := by
  let p (s : List (T3 3 3 2)) (t : Step3 3 3 2) : Bool :=
    t.1 ∈ s && t.2.1 ∈ s && t.2.2.1 ∈ s && chkGS t.1 t.2.1 t.2.2.1 t.2.2.2
  let st : List (Step3 3 3 2) := [((0,1,1),(2,1,0),(2,2,1),(0,2,0)),
    ((0,0,0),(1,0,1),(1,2,0),(0,2,1)), ((0,0,0),(0,2,0),(1,2,0),(1,0,0)),
    ((0,0,0),(0,1,1),(1,0,1),(1,1,0)), ((0,0,0),(0,1,1),(1,0,0),(1,1,1)),
    ((0,0,0),(0,2,0),(1,0,1),(1,2,1)), ((0,0,0),(0,2,1),(2,2,1),(2,0,0)),
    ((0,0,0),(0,1,1),(2,1,0),(2,0,1)), ((0,0,0),(0,1,1),(2,0,0),(2,1,1)),
    ((0,0,0),(0,2,0),(2,0,0),(2,2,0)), ((0,0,0),(0,2,0),(0,2,1),(0,0,1)),
    ((0,0,0),(0,0,1),(0,1,1),(0,1,0))]
  exact satisfiesGSProp_iff.mpr fun β ↦ (tensorTriple_eta β) ▸ in_fold3 (fun _ _ hs hc ↦ by
      simp only [p, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact .step (gs_chk hc.2) (hs _ hc.1.1.1) (hs _ hc.1.1.2) (hs _ hc.1.2))
    st ex2L (fun _ hx ↦ .base (mem_ex2.mpr (by rw [t3i_t3]; exact hx))) (β 0, β 1, β 2)
      ((by decide : ∀ x, x ∈ fold3 p st ex2L) _)
/-- The square-propagated set of `example2Mask` equals `example2Mask` itself. -/
theorem sPropSet_example2Mask :
    sPropSet example2Mask = (example2Mask : Set (TensorGrid ![3, 3, 2])) := by
  have hno : ∀ a ∈ ex2L, ∀ b ∈ ex2L, ∀ c ∈ ex2L, a ≠ c → b ≠ c →
      ¬ ∀ m : Fin 3, t3c a m = t3c c m ∨ t3c b m = t3c c m := by decide
  ext β; simp only [mem_sPropSet_iff, Finset.mem_coe]
  refine ⟨fun h ↦ InSProp.recOn h (fun hα ↦ hα) fun {α₁ α₂ α₃ _} hsq _ _ _ i₁ i₂ i₃ ↦ ?_, .base⟩
  have hnd := (isSquare_iff.mp hsq).1; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  exact absurd (fun m ↦ by
      rw [← t3_val (t3i α₁), ← t3_val (t3i α₂), ← t3_val (t3i α₃), t3_t3i, t3_t3i, t3_t3i]
      simpa only [← Fin.ext_iff] using
        (hsq.coord_eq_or_eq m).elim (Or.inl ∘ And.left) (Or.inr ∘ And.right))
    (hno _ (mem_ex2.mp i₁) _ (mem_ex2.mp i₂) _ (mem_ex2.mp i₃)
      (mt (congr_arg t3) (by simpa [t3_t3i] using hnd.1.2.1))
      (mt (congr_arg t3) (by simpa [t3_t3i] using hnd.2.1.1)))
/-- The six-observation mask `example2Mask` on `![3, 3, 2]` fails square propagation. -/
theorem not_satisfiesSProp_example2Mask : ¬ SatisfiesSProp example2Mask := fun h ↦ by
  have hm := mem_sPropSet_iff.mpr (satisfiesSProp_iff.mp h (t3 (0, 1, 0)))
  rw [sPropSet_example2Mask, Finset.mem_coe, mem_ex2, t3i_t3] at hm; exact absurd hm (by decide)

/-- Sixteen-observation mask on `![6, 6, 6]` with six $\mathbb{F}_2$-dependent entries. -/
def example3PrintedMask : Finset (TensorGrid ![6, 6, 6]) :=
  let t : Fin 6 → Fin 6 → Fin 6 → TensorGrid ![6, 6, 6] := fun i j k ↦ tensorTriple i j k
  {t 0 0 0, t 1 1 0, t 2 2 0, t 3 0 1, t 2 3 1, t 1 4 1, t 4 1 2, t 5 2 2,
   t 0 3 2, t 3 1 3, t 0 4 3, t 2 5 3, t 1 5 4, t 4 0 4, t 3 2 5, t 4 4 5}
private def ex3Dep6 : Fin 6 → T3 6 6 6 := ![(0,0,0),(1,1,0),(3,0,1),(1,4,1),(3,1,3),(0,4,3)]
/-- The binary indicator matrix of `example3PrintedMask` has rank strictly less than `16`. -/
theorem rank_indicatorMatrixF2_example3PrintedMask_lt :
    (indicatorMatrixF2 example3PrintedMask).rank < 16 := by
  have hcard : example3PrintedMask.card ≤ 16 := by
    dsimp only [example3PrintedMask]
    iterate 15 refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact (Finset.card_singleton _).le
  have hsub : ∀ i : Fin 6, t3 (ex3Dep6 i) ∈ example3PrintedMask := fun i ↦ by
    simp only [example3PrintedMask, Finset.mem_insert, Finset.mem_singleton, t3_eq]
    revert i; decide
  have hinj : Function.Injective fun i : Fin 6 ↦ (⟨t3 (ex3Dep6 i), hsub i⟩ :
      example3PrintedMask) := fun i j h ↦ (by decide : ∀ i j : Fin 6, ex3Dep6 i = ex3Dep6 j →
    i = j) i j (t3_inj (congr_arg Subtype.val h))
  let M := (indicatorMatrixF2 example3PrintedMask)ᵀ
  let S : Finset example3PrintedMask := Finset.univ.image fun i ↦ ⟨t3 (ex3Dep6 i), hsub i⟩
  let w : example3PrintedMask → ZMod 2 := fun α ↦ if α ∈ S then 1 else 0
  have hw_ker : w ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext ⟨m, v⟩
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, indicatorMatrixF2_apply, w,
      mul_ite, mul_one, mul_zero, Pi.zero_apply]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    simpa only [Fin.ext_iff, t3_val] using (by decide : ∀ (m : Fin 3) (u : Fin 6),
      (∑ x : Fin 6, if t3c (ex3Dep6 x) m = u.1 then (1 : ZMod 2) else 0) = 0)
      m ⟨v.1, by fin_cases m <;> exact v.2⟩
  have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := fun hbot ↦ (by decide : (1 : ZMod 2) ≠ 0) <| by
    have hz := (Submodule.mem_bot (ZMod 2)).mp (hbot ▸ hw_ker)
    simpa [w, S] using congr_fun hz ⟨t3 (ex3Dep6 0), hsub 0⟩
  have hnull := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hnull
  have := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hker_ne)
  rw [← Matrix.rank_transpose]; change Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) < 16
  omega
/-- Disproof of unique recovery for `example3PrintedMask` on `![6, 6, 6]`. -/
theorem not_satisfiesUniqueRecovery_example3PrintedMask :
    ¬ SatisfiesUniqueRecovery example3PrintedMask := by
  rw [satisfiesUniqueRecovery_iff_rank_indicatorMatrixF2 (by decide) (by decide)]
  exact (by rw [totalDim_def, Fin.sum_univ_three]; rfl : totalDim ![6, 6, 6] - 3 + 1 = 16) ▸
    ne_of_lt rank_indicatorMatrixF2_example3PrintedMask_lt

/-- Repaired 16-observation mask on `![6, 6, 6]` of rank `16` with trivial GS-closure. -/
def example3RepairedMask : Finset (TensorGrid ![6, 6, 6]) :=
  let t : Fin 6 → Fin 6 → Fin 6 → TensorGrid ![6, 6, 6] := fun i j k ↦ tensorTriple i j k
  {t 0 0 0, t 1 1 0, t 2 2 0, t 3 3 1, t 5 0 1, t 1 4 1, t 4 1 2, t 5 2 2,
   t 0 3 2, t 3 1 3, t 0 4 3, t 2 5 3, t 1 5 4, t 4 0 4, t 3 2 5, t 4 4 5}
private def ex3RepTups : Fin 16 → T3 6 6 6 := ![(0,0,0),(1,1,0),(2,2,0),(3,3,1),(5,0,1),
  (1,4,1),(4,1,2),(5,2,2),(0,3,2),(3,1,3),(0,4,3),(2,5,3),(1,5,4),(4,0,4),(3,2,5),(4,4,5)]
private lemma ex3Rep_eq :
    example3RepairedMask = Finset.univ.image (fun i : Fin 16 ↦ t3 (ex3RepTups i)) :=
  Finset.Subset.antisymm (by simp only [example3RepairedMask, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, Finset.mem_image, Finset.mem_univ, true_and, t3_eq]; exact
    ⟨⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩,⟨4,rfl⟩,⟨5,rfl⟩,⟨6,rfl⟩,⟨7,rfl⟩,⟨8,rfl⟩,⟨9,rfl⟩,⟨10,rfl⟩,
     ⟨11,rfl⟩,⟨12,rfl⟩,⟨13,rfl⟩,⟨14,rfl⟩,⟨15,rfl⟩⟩) (Finset.image_subset_iff.mpr fun i _ ↦ by
    simp only [example3RepairedMask, Finset.mem_insert, Finset.mem_singleton, t3_eq]
    revert i; decide)
private def ex3PivotCols : Fin 16 → Fin 3 × Fin 6 := ![(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),
  (1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4)]
private def ex3InvMasks : Fin 16 → ℕ := ![30448,18950,47006,46595,19822,45104,14184,2973,62979,
  12611,52590,16793,34632,18099,49054,23046]
/-- The binary indicator matrix of `example3RepairedMask` has full rank `16` over `ZMod 2`. -/
theorem rank_indicatorMatrixF2_example3RepairedMask :
    (indicatorMatrixF2 example3RepairedMask).rank = 16 := by
  have hle : (indicatorMatrixF2 example3RepairedMask).rank ≤ 16 := by
    have := rank_indicatorMatrixF2_le (by decide) (by decide) example3RepairedMask
    have htot : totalDim ![6, 6, 6] - 3 + 1 = 16 := by rw [totalDim_def, Fin.sum_univ_three]; rfl
    omega
  let r_idx : Fin 16 → example3RepairedMask := fun i ↦
    ⟨t3 (ex3RepTups i), by rw [ex3Rep_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let cols : Fin 16 → ModeCoord ![6, 6, 6] := fun k ↦ ⟨(ex3PivotCols k).1,
    ⟨(ex3PivotCols k).2.1, by match (ex3PivotCols k).1 with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => exact (ex3PivotCols k).2.2⟩⟩
  let B := (indicatorMatrixF2 example3RepairedMask).submatrix r_idx cols
  have hprod : ((List.finRange 16).all fun a ↦ (List.finRange 16).all fun b ↦
      (∑ k : Fin 16, (if t3c (ex3RepTups a) (ex3PivotCols k).1 = (ex3PivotCols k).2.1 then
        (1 : ZMod 2) else 0) * (if (ex3InvMasks k).testBit b.1 then 1 else 0)) ==
        if a = b then 1 else 0) = true := by decide
  have hmul : B * Matrix.of (fun i j : Fin 16 ↦
      if (ex3InvMasks i).testBit j.1 then (1 : ZMod 2) else 0) = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.one_apply, B, Matrix.submatrix_apply,
      Matrix.of_apply, indicatorMatrixF2_apply, r_idx]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
      (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hprod i (by simp)) j (by simp)))
    simp [cols, Fin.ext_iff, t3_val]
  have hdet : B.det ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 := congr_arg Matrix.det hmul; rwa [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact le_antisymm hle ((by simpa using Matrix.rank_of_det_ne_zero hdet : B.rank = 16) ▸
    Matrix.rank_submatrix_le (indicatorMatrixF2 example3RepairedMask) r_idx cols)
/-- The repaired 16-observation mask `example3RepairedMask` satisfies unique recovery. -/
theorem satisfiesUniqueRecovery_example3RepairedMask :
    SatisfiesUniqueRecovery example3RepairedMask := by
  rw [satisfiesUniqueRecovery_iff_rank_indicatorMatrixF2 (by decide) (by decide),
    rank_indicatorMatrixF2_example3RepairedMask, totalDim_def, Fin.sum_univ_three]; rfl
private lemma isGS_mode_pair {d : ℕ} {n : Fin d → ℕ} {α₁ α₂ α₃ β : TensorGrid n}
    (hsq : IsGeneralizedSquare α₁ α₂ α₃ β) (k : Fin d) :
    α₁ k = α₂ k ∨ α₁ k = α₃ k ∨ α₂ k = α₃ k := by
  by_contra hnot; push Not at hnot; obtain ⟨h12, h13, h23⟩ := hnot
  have hsum := (isGeneralizedSquare_iff.mp hsq).2
  have hc1 := congr_fun hsum ⟨k, α₁ k⟩; have hc2 := congr_fun hsum ⟨k, α₂ k⟩
  simp only [Pi.add_apply, Pi.zero_apply, indicatorVecF2_apply, ↓reduceIte,
    h12, h12.symm, h13.symm, h23.symm] at hc1 hc2
  exact h12 ((by by_contra hne; simp [hne] at hc1 : β k = α₁ k).symm.trans
    (by by_contra hne; simp [hne] at hc2 : β k = α₂ k))
/-- The generalized-square propagated set of `example3RepairedMask` equals itself. -/
theorem gsPropSet_example3RepairedMask :
    gsPropSet example3RepairedMask = (example3RepairedMask : Set (TensorGrid ![6, 6, 6])) := by
  have hno : ((List.finRange 16).all fun i ↦ (List.finRange 16).all fun j ↦
      (List.finRange 16).all fun m ↦ i == j || i == m || j == m || !((List.finRange 3).all
        fun d ↦ let u := t3c (ex3RepTups i) d; let v := t3c (ex3RepTups j) d
          let w := t3c (ex3RepTups m) d; u == v || u == w || v == w)) = true := by decide
  rw [ex3Rep_eq]; ext β; simp only [mem_gsPropSet_iff, Finset.mem_coe]
  refine ⟨fun h ↦ InGSProp.recOn h (fun hα ↦ hα) fun hsq _ _ _ ih₁ ih₂ ih₃ ↦ ?_, .base⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ih₁; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ih₂
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp ih₃
  have hnd := (isGeneralizedSquare_iff.mp hsq).1; simp only [List.nodup_cons, List.mem_cons] at hnd
  have hijm := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hno i (by simp)) j (by simp)) m (by simp)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false, List.mem_finRange, true_and,
    beq_iff_eq] at hijm
  rcases hijm with ((rfl | rfl) | rfl) | ⟨d, _⟩
  · exact False.elim (hnd.1 (.inl rfl))
  · exact False.elim (hnd.1 (.inr (.inl rfl)))
  · exact False.elim (hnd.2.1 (.inl rfl))
  · exact absurd (by simpa only [Fin.ext_iff, t3_val] using isGS_mode_pair hsq d)
      fun h ↦ by rcases h with h | h | h <;> simp_all
/-- The repaired 16-observation mask `example3RepairedMask` fails GS-propagation. -/
theorem not_satisfiesGSProp_example3RepairedMask :
    ¬ SatisfiesGSProp example3RepairedMask := fun h ↦ by
  have hm := mem_gsPropSet_iff.mpr (satisfiesGSProp_iff.mp h (t3 (0, 1, 0)))
  rw [gsPropSet_example3RepairedMask, ex3Rep_eq, Finset.mem_coe] at hm
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  exact (by decide : ∀ i : Fin 16, ex3RepTups i ≠ (0, 1, 0)) i (t3_inj hi)

/-- Eight-observation mask on `![3, 4, 3]` separating S-propagation from SR-propagation. -/
def example4MaskProp : Finset (TensorGrid ![3, 4, 3]) :=
  let t : Fin 3 → Fin 4 → Fin 3 → TensorGrid ![3, 4, 3] := fun i j k ↦ tensorTriple i j k
  {t 0 0 0, t 0 1 1, t 1 0 1, t 1 1 1, t 2 2 1, t 2 0 2, t 2 2 2, t 1 3 2}
private def ex4L : List (T3 3 4 3) :=
  [(0,0,0),(0,1,1),(1,0,1),(1,1,1),(2,2,1),(2,0,2),(2,2,2),(1,3,2)]
private lemma mem_ex4 {α : TensorGrid ![3, 4, 3]} : α ∈ example4MaskProp ↔ t3i α ∈ ex4L := by
  nth_rw 1 [← t3_t3i α]; simp [example4MaskProp, ex4L, t3_eq]
private lemma inSRProp_ex4_of_ne {β : TensorGrid ![3, 4, 3]} (hβ : β ≠ t3 (2, 3, 0)) :
    InSRProp example4MaskProp β := by
  let st : List (Step3 3 4 3) := [((0,1,1),(1,1,1),(1,0,1),(0,0,1)),
    ((0,0,0),(0,1,1),(1,1,1),(1,0,0)), ((0,0,0),(1,0,1),(1,1,1),(0,1,0)),
    ((2,2,1),(2,2,2),(2,0,2),(2,0,1)), ((1,3,2),(2,2,2),(2,2,1),(1,3,1)),
    ((1,0,1),(2,0,2),(2,2,2),(1,2,1)), ((1,0,1),(2,2,1),(2,2,2),(1,0,2)),
    ((0,1,1),(2,2,1),(2,2,2),(0,1,2)), ((1,1,1),(2,2,1),(2,2,2),(1,1,2)),
    ((1,1,1),(1,0,1),(2,0,2),(2,1,2)), ((0,0,0),(2,0,2),(2,2,2),(0,2,0)),
    ((1,1,1),(1,0,1),(2,0,1),(2,1,1)), ((0,1,1),(1,1,1),(1,2,1),(0,2,1)),
    ((0,1,1),(1,1,1),(1,3,1),(0,3,1)), ((1,3,2),(1,0,1),(2,0,1),(2,3,2)),
    ((2,2,1),(2,2,2),(2,3,2),(2,3,1)), ((0,1,1),(1,1,1),(1,0,2),(0,0,2)),
    ((2,2,2),(2,0,2),(1,0,2),(1,2,2)), ((0,1,1),(1,1,1),(1,2,2),(0,2,2)),
    ((0,1,1),(1,1,1),(1,3,2),(0,3,2)), ((0,0,0),(1,0,1),(1,3,1),(0,3,0)),
    ((0,0,0),(0,1,1),(2,1,1),(2,0,0)), ((1,1,1),(0,1,1),(0,1,0),(1,1,0)),
    ((1,1,1),(1,0,1),(2,0,0),(2,1,0)), ((1,1,1),(0,1,1),(0,2,0),(1,2,0)),
    ((2,2,2),(2,0,2),(2,0,0),(2,2,0)), ((1,3,2),(2,0,2),(2,0,0),(1,3,0))]
  rcases (by decide : ∀ x : T3 3 4 3, x = (2, 3, 0) ∨ x ∈ fold3 (srP ex4L) st ex4L)
      (β 0, β 1, β 2) with h | h
  · exact absurd (by rw [← tensorTriple_eta β]; exact congr_arg t3 h) hβ
  · exact (tensorTriple_eta β) ▸ inSR_fold3 (fun _ hx ↦ mem_ex4.mpr (by rw [t3i_t3]; exact hx))
      st (β 0, β 1, β 2) h
/-- The square-restricted propagated set of `example4MaskProp` omits only `(2, 3, 0)`. -/
theorem srPropSet_example4MaskProp : srPropSet example4MaskProp =
    ({tensorTriple (n := ![3, 4, 3]) (2 : Fin 3) (3 : Fin 4) (0 : Fin 3)} :
      Set (TensorGrid ![3, 4, 3]))ᶜ := by
  have hno : ∀ z ∈ ex4L, ∀ a ∈ ex4L, z ≠ a →
      ¬ ∀ m : Fin 3, t3c z m = t3c a m ∨ t3c z m = t3c ((2, 3, 0) : T3 3 4 3) m := by decide
  have hnot : ∀ γ, InSRProp example4MaskProp γ → γ ≠ t3 (2, 3, 0) := fun γ hγ ↦
    InSRProp.recOn hγ (fun hα h ↦ absurd (mem_ex4.mp hα) (by rw [h, t3i_t3]; decide))
      fun {α₁ _ α₂ _} hsq hα₁ hα₂ _ _ h ↦ by
        have hnd := (isSquare_iff.mp hsq).1
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
        refine hno _ (mem_ex4.mp hα₁) _ (mem_ex4.mp hα₂)
          (mt (congr_arg t3) (by simpa [t3_t3i] using hnd.1.2.1)) fun m ↦ ?_
        rw [← t3_val (t3i α₁), ← t3_val (t3i α₂), t3_t3i, t3_t3i, ← t3_val]
        simpa only [← Fin.ext_iff, ← h] using
          (hsq.coord_eq_or_eq m).elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)
  ext β; simp only [mem_srPropSet_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun h he ↦ hnot _ h he, inSRProp_ex4_of_ne⟩
/-- The `[3] × [4] × [3]` mask `example4MaskProp` fails square-restricted propagation. -/
theorem not_satisfiesSRProp_example4MaskProp : ¬ SatisfiesSRProp example4MaskProp := fun h ↦ by
  have hm := mem_srPropSet_iff.mpr (satisfiesSRProp_iff.mp h (t3 (2, 3, 0)))
  rw [srPropSet_example4MaskProp, Set.mem_compl_iff, Set.mem_singleton_iff] at hm; exact hm rfl
/-- The `[3] × [4] × [3]` mask `example4MaskProp` satisfies square propagation. -/
theorem satisfiesSProp_example4MaskProp : SatisfiesSProp example4MaskProp :=
  have hin (x : T3 3 4 3) (hx : x ≠ (2, 3, 0)) : InSProp example4MaskProp (t3 x) :=
    (inSRProp_ex4_of_ne (t3_inj.ne hx)).inSProp
  satisfiesSProp_iff.mpr fun β ↦ if hβ : β = t3 (2, 3, 0) then
    hβ ▸ .step (sq_chk (x₁ := (1,3,1)) (x₂ := (2,1,0)) (x₃ := (1,1,1)) (x₄ := (2,3,0))
      (by decide)) (hin _ (by decide)) (hin _ (by decide)) (hin _ (by decide))
  else (inSRProp_ex4_of_ne hβ).inSProp

private def ex1L : List (T3 2 2 2) := [(0,0,0),(0,1,1),(1,0,1),(1,1,1)]
private lemma mem_ex1 {α : TensorGrid ![2, 2, 2]} : α ∈ example1Mask ↔ t3i α ∈ ex1L := by
  nth_rw 1 [← t3_t3i α]; simp [mem_example1Mask_iff, ex1L, t3_eq]
/-- The four-observation mask `example1Mask` on `![2, 2, 2]` satisfies SR-propagation. -/
theorem satisfiesSRProp_example1Mask : SatisfiesSRProp example1Mask := by
  let st : List (Step3 2 2 2) := [((0,1,1),(1,1,1),(1,0,1),(0,0,1)),
    ((0,0,0),(0,1,1),(1,1,1),(1,0,0)), ((0,0,0),(1,0,1),(1,1,1),(0,1,0)),
    ((1,1,1),(0,1,1),(0,1,0),(1,1,0))]
  exact satisfiesSRProp_iff.mpr fun β ↦ (tensorTriple_eta β) ▸
    inSR_fold3 (fun _ hx ↦ mem_ex1.mpr (by rw [t3i_t3]; exact hx)) st (β 0, β 1, β 2)
      ((by decide : ∀ x, x ∈ fold3 (srP ex1L) st ex1L) _)
private def HasIsolatedCoord {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : Prop :=
  ∃ (γ α₀ : TensorGrid n) (k : Fin d), γ ∈ Ω ∧ α₀ ∈ Ω ∧ α₀ k ≠ γ k ∧
    (∀ ω ∈ Ω, ω k = γ k → ω = γ) ∧ ∀ ω ∈ Ω, ω ≠ γ → ¬ SharesAllButOneCoord ω γ
private lemma not_satisfiesAProp_of_hasIsolatedCoord {d : ℕ} {n : Fin d → ℕ}
    {Ω : Finset (TensorGrid n)} (hiso : HasIsolatedCoord Ω) : ¬ SatisfiesAProp Ω := by
  obtain ⟨γ, α₀, k, _, _, hne_k, huniq, hnosh⟩ := hiso
  have hsymm : ∀ a b : TensorGrid n, SharesAllButOneCoord a b → SharesAllButOneCoord b a :=
    fun _ _ h ↦ by simpa only [sharesAllButOneCoord_iff, eq_comm] using h
  rw [satisfiesAProp_iff]; rintro ⟨p, seq, hseq, hconn, hcov⟩
  obtain ⟨r₁, hr₁⟩ := coversCoordinates_iff.mp hcov k (γ k)
  obtain ⟨r₂, hr₂⟩ := coversCoordinates_iff.mp hcov k (α₀ k)
  have hiff : ∀ r (hr : r < p), seq ⟨r, hr⟩ = γ ↔ seq ⟨0, Nat.zero_lt_of_lt r₁.2⟩ = γ :=
    fun r ↦ Nat.strongRecOn r fun r ih hr ↦ by
      rcases eq_or_ne r 0 with rfl | hr0; · exact Iff.rfl
      obtain ⟨i, hik, hsh⟩ := isStronglyConnectedSeq_iff.mp hconn ⟨r, hr⟩ (Nat.pos_of_ne_zero hr0)
      exact ⟨fun he ↦ (ih i.1 hik i.2).mp (by_contra fun hne ↦
          hnosh _ (hseq i) hne (hsymm _ _ (he ▸ hsh))),
        fun he ↦ by_contra fun hne ↦ hnosh _ (hseq _) hne (((ih i.1 hik i.2).mpr he) ▸ hsh)⟩
  exact hne_k (hr₂.symm.trans (congr_fun
    ((hiff r₂.1 r₂.2).mpr ((hiff r₁.1 r₁.2).mp (huniq _ (hseq r₁) hr₁))) k))
private lemma hasIsolatedCoord_example1Mask : HasIsolatedCoord example1Mask := by
  refine ⟨t3 (0, 0, 0), t3 (1, 1, 1), 2, mem_ex1.mpr (by rw [t3i_t3]; decide),
    mem_ex1.mpr (by rw [t3i_t3]; decide),
    fun h ↦ absurd (congr_arg Fin.val h) (by simp only [t3_val]; decide), fun ω hω hk ↦ ?_,
    fun ω hω hne hsh ↦ ?_⟩
  · have hk' : (t3i ω).2.2.1 = 0 := by have h' := congr_arg Fin.val hk; rwa [t3_val] at h'
    rw [← t3_t3i ω, (by decide : ∀ x ∈ ex1L, t3c x 2 = 0 → x = (0, 0, 0)) _ (mem_ex1.mp hω) hk']
  · rw [sharesAllButOneCoord_iff, Finset.card_filter] at hsh
    exact (by decide : ∀ x ∈ ex1L, x ≠ ((0, 0, 0) : T3 2 2 2) →
      (∑ m : Fin 3, if t3c x m = t3c ((0, 0, 0) : T3 2 2 2) m then 1 else 0) ≠ 2)
      (t3i ω) (mem_ex1.mp hω) (by intro h; exact hne (by rw [← t3_t3i ω, h]))
      (by simpa only [Fin.ext_iff, ← t3_val, t3_t3i] using hsh)
/-- The four-observation mask `example1Mask` on `![2, 2, 2]` fails axes propagation. -/
theorem not_satisfiesAProp_example1Mask : ¬ SatisfiesAProp example1Mask :=
  not_satisfiesAProp_of_hasIsolatedCoord hasIsolatedCoord_example1Mask
/-- Four-observation mask `{(0,0,0), (0,1,0), (0,1,1), (1,1,1)}` on `![2, 2, 2]`. -/
def example8Mask : Finset (TensorGrid ![2, 2, 2]) :=
  let t : Fin 2 → Fin 2 → Fin 2 → TensorGrid ![2, 2, 2] := fun i j k ↦ tensorTriple i j k
  {t 0 0 0, t 0 1 0, t 0 1 1, t 1 1 1}
/-- The four-observation mask `example8Mask` on `![2, 2, 2]` satisfies axes propagation. -/
theorem satisfiesAProp_example8Mask : SatisfiesAProp example8Mask := by
  let tups : Fin 4 → T3 2 2 2 := ![(0,0,0),(0,1,0),(0,1,1),(1,1,1)]
  refine satisfiesAProp_iff.mpr ⟨4, fun i ↦ t3 (tups i), fun k ↦ ?_, ?_, ?_⟩
  · simp only [example8Mask, Finset.mem_insert, Finset.mem_singleton, t3_eq]; revert k; decide
  · refine isStronglyConnectedSeq_iff.mpr fun k hk ↦ ?_
    obtain ⟨i, hik, hcnt⟩ := (by decide : ∀ k : Fin 4, 0 < k.1 → ∃ i : Fin 4, i.1 < k.1 ∧
      (∑ m : Fin 3, if t3c (tups k) m = t3c (tups i) m then 1 else 0) = 2) k hk
    exact ⟨i, hik, sharesAllButOneCoord_iff.mpr <| by
      simpa only [Finset.card_filter, Fin.ext_iff, t3_val] using hcnt⟩
  · refine coversCoordinates_iff.mpr fun m v ↦ ?_
    obtain ⟨i, hi⟩ := (by decide : ∀ (m : Fin 3) (v : Fin 2), ∃ i : Fin 4, t3c (tups i) m = v.1)
      m ⟨v.1, by fin_cases m <;> exact v.2⟩
    exact ⟨i, Fin.ext ((t3_val (tups i) m).trans hi)⟩

/-! ### 3. Inductive spoke-lifting and strictness of all implications for $d \ge 3$ -/
private def extDim {d : ℕ} (n : Fin d → ℕ) : Fin (d + 1) → ℕ
  | ⟨0, _⟩ => 2 | ⟨k + 1, hk⟩ => n ⟨k, Nat.lt_of_succ_lt_succ hk⟩
section SL
variable {d : ℕ} {n : Fin d → ℕ}
private def extCons (b : Fin 2) (α : TensorGrid n) : TensorGrid (extDim n)
  | ⟨0, _⟩ => b | ⟨k + 1, hk⟩ => α ⟨k, Nat.lt_of_succ_lt_succ hk⟩
private def extTail (β : TensorGrid (extDim n)) : TensorGrid n := fun k ↦ β k.succ
private def spokeLift (Ω : Finset (TensorGrid n)) (α₀ : TensorGrid n) :
    Finset (TensorGrid (extDim n)) := insert (extCons 1 α₀) (Ω.image (extCons 0))
private lemma mem_sl {Ω : Finset (TensorGrid n)} {α₀ α : TensorGrid n} (h : α ∈ Ω) :
    extCons 0 α ∈ spokeLift Ω α₀ := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
private lemma tail_mem_sl {Ω : Finset (TensorGrid n)} {α₀ : TensorGrid n} (hα₀ : α₀ ∈ Ω)
    {β : TensorGrid (extDim n)} (hβ : β ∈ spokeLift Ω α₀) : extTail β ∈ Ω :=
  (Finset.mem_insert.mp hβ).elim (· ▸ hα₀) fun hm ↦
    let ⟨_, hα, he⟩ := Finset.mem_image.mp hm; he ▸ hα
private lemma tail_sum_indF2 {β₁ β₂ β₃ β₄ : TensorGrid (extDim n)}
    (hsq : IsGeneralizedSquare β₁ β₂ β₃ β₄) :
    indicatorVecF2 (extTail β₁) + indicatorVecF2 (extTail β₂) +
      indicatorVecF2 (extTail β₃) + indicatorVecF2 (extTail β₄) = 0 := by
  ext ⟨k, j⟩; have h := congr_fun (isGeneralizedSquare_iff.mp hsq).2 ⟨k.succ, j⟩
  simp only [Pi.add_apply, Pi.zero_apply, indicatorVecF2_apply, extTail] at h ⊢
  convert h <;> congr!
private lemma step_tail_deg {P : TensorGrid n → Prop} {β₁ β₂ β₃ γ : TensorGrid (extDim n)}
    (hsq : IsGeneralizedSquare β₁ β₂ β₃ γ)
    (hnd : ¬ [extTail β₁, extTail β₂, extTail β₃, extTail γ].Nodup)
    (h1 : P (extTail β₁)) (h2 : P (extTail β₂)) (h3 : P (extTail β₃)) : P (extTail γ) := by
  have heq : ∀ {x y : TensorGrid n}, (∀ t, indicatorVecF2 x t = indicatorVecF2 y t) → x = y :=
    fun {x y} h ↦ funext fun k ↦ by_contra fun hn ↦ by
      have hc := h ⟨k, x k⟩; simp [Ne.symm hn] at hc
  have hz : ∀ a b c d : ZMod 2, a + b + c + d = 0 →
      (a = b → d = c) ∧ (a = c → d = b) ∧ (b = c → d = a) := by decide
  have hfn := congr_fun (tail_sum_indF2 hsq)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
    and_true, not_and_or, not_or, Classical.not_not] at hnd
  rcases hnd with (he | he | he) | (he | he) | he
  exacts [(heq fun c ↦ (hz _ _ _ _ (hfn c)).1 (congr_arg (indicatorVecF2 · c) he)) ▸ h3,
    (heq fun c ↦ (hz _ _ _ _ (hfn c)).2.1 (congr_arg (indicatorVecF2 · c) he)) ▸ h2, he ▸ h1,
    (heq fun c ↦ (hz _ _ _ _ (hfn c)).2.2 (congr_arg (indicatorVecF2 · c) he)) ▸ h1,
    he ▸ h2, he ▸ h3]
private lemma inGSProp_tail {Ω : Finset (TensorGrid n)} {α₀ : TensorGrid n} (hα₀ : α₀ ∈ Ω)
    {β : TensorGrid (extDim n)} (h : InGSProp (spokeLift Ω α₀) β) : InGSProp Ω (extTail β) :=
  InGSProp.recOn h (fun hβ ↦ .base (tail_mem_sl hα₀ hβ)) fun hsq _ _ _ ih₁ ih₂ ih₃ ↦
    if hnd : _ then .step (isGeneralizedSquare_iff.mpr ⟨hnd, tail_sum_indF2 hsq⟩) ih₁ ih₂ ih₃
    else step_tail_deg hsq hnd ih₁ ih₂ ih₃
private lemma inSProp_tail {Ω : Finset (TensorGrid n)} {α₀ : TensorGrid n} (hα₀ : α₀ ∈ Ω)
    {β : TensorGrid (extDim n)} (h : InSProp (spokeLift Ω α₀) β) : InSProp Ω (extTail β) :=
  InSProp.recOn h (fun hβ ↦ .base (tail_mem_sl hα₀ hβ)) fun hsq _ _ _ ih₁ ih₂ ih₃ ↦
    let ⟨_, hM, hm⟩ := isSquare_iff.mp hsq
    if hnd : _ then .step (isSquare_iff.mpr ⟨hnd, (hM ·.succ), (hm ·.succ)⟩) ih₁ ih₂ ih₃
    else step_tail_deg hsq.isGeneralizedSquare hnd ih₁ ih₂ ih₃
private lemma inSRProp_tail {Ω : Finset (TensorGrid n)} {α₀ : TensorGrid n} (hα₀ : α₀ ∈ Ω)
    {β : TensorGrid (extDim n)} (h : InSRProp (spokeLift Ω α₀) β) : InSRProp Ω (extTail β) :=
  InSRProp.recOn h (fun hβ ↦ .base (tail_mem_sl hα₀ hβ)) fun hsq hβ₁ hβ₂ _ ih ↦
    let ⟨_, hM, hm⟩ := isSquare_iff.mp hsq
    let h₁ := tail_mem_sl hα₀ hβ₁; let h₂ := tail_mem_sl hα₀ hβ₂
    if hnd : _ then .step (isSquare_iff.mpr ⟨hnd, (hM ·.succ), (hm ·.succ)⟩) h₁ h₂ ih
    else step_tail_deg hsq.isGeneralizedSquare hnd (.base h₁) ih (.base h₂)
private lemma forall_spokeLift {Ω : Finset (TensorGrid n)} {α₀ : TensorGrid n} (hα₀ : α₀ ∈ Ω)
    {P : TensorGrid (extDim n) → Prop} (hbase : ∀ ω ∈ spokeLift Ω α₀, P ω)
    (hemb : ∀ α : TensorGrid n, P (extCons 0 α))
    (hstep : ∀ α₁ δ α₂ γ : TensorGrid (extDim n), IsSquare α₁ δ α₂ γ →
      α₁ ∈ spokeLift Ω α₀ → α₂ ∈ spokeLift Ω α₀ → P δ → P γ) :
    ∀ β : TensorGrid (extDim n), P β := fun β ↦ by
  rw [show β = extCons (β 0) (extTail β) from funext fun | ⟨0,_⟩ => rfl | ⟨_+1,_⟩ => rfl]
  rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) (β 0) with h0 | h1; · exact h0 ▸ hemb _
  rw [h1]; have hsp : extCons 1 α₀ ∈ spokeLift Ω α₀ := Finset.mem_insert_self _ _
  by_cases heq : extTail β = α₀; · exact heq ▸ hbase _ hsp
  have hupd : Function.update (extCons (n := n) 0 (extTail β)) 0 (extCons (n := n) 1 α₀ 0) =
      extCons 1 (extTail β) := funext fun
    | ⟨0, _⟩ => Function.update_self 0 _ _
    | ⟨k + 1, hk⟩ => Function.update_of_ne (Fin.succ_ne_zero ⟨k, Nat.lt_of_succ_lt_succ hk⟩) _ _
  exact hstep _ _ _ _ (hupd ▸ isSq_off (α₁ := extCons 1 α₀) (α₂ := extCons 0 α₀)
    (δ := extCons 0 (extTail β)) (mt (congr_arg Fin.val) (by decide : (1 : Fin 2).1 ≠ 0))
    (fun | ⟨0, _⟩, hm => absurd rfl hm | ⟨_ + 1, _⟩, _ => rfl) rfl
    (fun h ↦ heq (congr_arg extTail h))) hsp (mem_sl hα₀) (hemb (extTail β))
private lemma isSquare_extCons {a₁ a₂ a₃ a₄ : TensorGrid n} (hsq : IsSquare a₁ a₂ a₃ a₄) :
    IsSquare (extCons 0 a₁) (extCons 0 a₂) (extCons 0 a₃) (extCons 0 a₄) :=
  let ⟨hnd, hM, hm⟩ := isSquare_iff.mp hsq
  isSquare_iff.mpr ⟨hnd.map fun _ _ h ↦ funext fun k ↦ congr_fun h k.succ,
    fun | ⟨0,_⟩ => rfl | ⟨k+1,hk⟩ => hM ⟨k, Nat.lt_of_succ_lt_succ hk⟩,
    fun | ⟨0,_⟩ => rfl | ⟨k+1,hk⟩ => hm ⟨k, Nat.lt_of_succ_lt_succ hk⟩⟩
private lemma isGS_extCons {a₁ a₂ a₃ a₄ : TensorGrid n} (hsq : IsGeneralizedSquare a₁ a₂ a₃ a₄) :
    IsGeneralizedSquare (extCons 0 a₁) (extCons 0 a₂) (extCons 0 a₃) (extCons 0 a₄) := by
  obtain ⟨hnd, hsum⟩ := isGeneralizedSquare_iff.mp hsq
  refine isGeneralizedSquare_iff.mpr ⟨hnd.map fun _ _ h ↦ funext fun k ↦ congr_fun h k.succ,
    funext fun ⟨m, j⟩ ↦ ?_⟩
  rcases m with ⟨_ | k, hm⟩
  · simp only [Pi.add_apply, Pi.zero_apply, indicatorVecF2_apply, extCons]
    exact (by decide : ∀ x : ZMod 2, x + x + x + x = 0) _
  · have h := congr_fun hsum ⟨⟨k, Nat.lt_of_succ_lt_succ hm⟩, j⟩
    simp only [Pi.add_apply, Pi.zero_apply, indicatorVecF2_apply, extCons] at h ⊢
    convert h <;> congr!
private lemma ur_spokeLift (hd : 0 < d) (hn : ∀ k : Fin d, 2 ≤ n k) {Ω : Finset (TensorGrid n)}
    {α₀ : TensorGrid n} (hα₀ : α₀ ∈ Ω) (hUR : SatisfiesUniqueRecovery Ω) :
    SatisfiesUniqueRecovery (spokeLift Ω α₀) := by
  classical
  have hpos : ∀ k, 0 < n k := fun k ↦ Nat.zero_lt_of_lt (hn k)
  refine ur_of_span (Nat.succ_pos d)
    (fun | ⟨0, _⟩ => Nat.two_pos | ⟨k + 1, hk⟩ => hpos ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
    (forall_spokeLift hα₀ (fun ω hω ↦ Submodule.subset_span ⟨⟨ω, hω⟩, rowF2 _ ⟨ω, hω⟩⟩)
      (fun α ↦ ?_) fun α₁ δ α₂ γ hsq h1 h2 hδ ↦ (indF2_eq_of_isGS hsq.isGeneralizedSquare) ▸
        add_mem (add_mem (Submodule.subset_span ⟨⟨α₁, h1⟩, rowF2 _ _⟩) hδ)
          (Submodule.subset_span ⟨⟨α₂, h2⟩, rowF2 _ _⟩))
  have hsp := Submodule.eq_of_le_of_finrank_eq (span_row_le_univ Ω) <| by
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row,
      (satisfiesUniqueRecovery_iff_rank_indicatorMatrixF2 hd hpos Ω).mp hUR,
      rank_indicatorMatrixF2_univ hd hpos]
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp
    (show indicatorVecF2 α ∈ Submodule.span (ZMod 2) (Set.range (indicatorMatrixF2 Ω).row) from
      hsp ▸ Submodule.subset_span ⟨⟨α, Finset.mem_univ α⟩, rowF2 _ ⟨α, Finset.mem_univ α⟩⟩)
  have hg_sum : (∑ ω : Ω, g ω) = 1 := by
    have h1 : (∑ j : Fin (n ⟨0, hd⟩), indicatorVecF2 α ⟨⟨0, hd⟩, j⟩) = 1 := by simp
    rw [← hg] at h1; simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply,
      indicatorMatrixF2_apply, smul_eq_mul] at h1
    rw [Finset.sum_comm] at h1; simpa [← Finset.mul_sum] using h1
  have hcomb : indicatorVecF2 (extCons 0 α) = ∑ ω : Ω, g ω • indicatorVecF2 (extCons 0 ω.1) := by
    ext ⟨m, j⟩; rcases m with ⟨_ | k, hm⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, indicatorVecF2_apply,
        show ∀ x : TensorGrid n, (if extCons 0 x ⟨0, hm⟩ = j then (1 : ZMod 2) else 0) =
          if extCons 0 α ⟨0, hm⟩ = j then 1 else 0 from fun _ ↦ rfl]
      rw [← Finset.sum_mul, hg_sum, one_mul]
    · let k' : Fin d := ⟨k, Nat.lt_of_succ_lt_succ hm⟩; let j' : Fin (n k') := ⟨j.1, j.2⟩
      have hc : ∀ x : TensorGrid n, (if extCons 0 x ⟨k + 1, hm⟩ = j then (1 : ZMod 2) else 0) =
          if x k' = j' then 1 else 0 := fun x ↦ by
        change (if x k' = j' then (1 : ZMod 2) else 0) = if x k' = j' then 1 else 0; congr!
      simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, indicatorMatrixF2_apply,
        smul_eq_mul, indicatorVecF2_apply, hc] using (congr_fun hg ⟨k', j'⟩).symm
  exact hcomb ▸ sum_mem fun ω _ ↦ Submodule.smul_mem _ (g ω)
    (Submodule.subset_span ⟨⟨extCons 0 ω.1, mem_sl ω.2⟩, rowF2 _ _⟩)
private lemma hasIso_spokeLift {Ω : Finset (TensorGrid n)} (hiso : HasIsolatedCoord Ω) :
    ∃ α₀ ∈ Ω, HasIsolatedCoord (spokeLift Ω α₀) := by
  classical
  obtain ⟨γ, α₀, k, hγΩ, hα₀Ω, hne_k, huniq, hnosh⟩ := hiso
  refine ⟨α₀, hα₀Ω, extCons 0 γ, extCons 0 α₀, k.succ, mem_sl hγΩ, mem_sl hα₀Ω, hne_k, ?_, ?_⟩
  · rintro ω' hω' hwk; rcases Finset.mem_insert.mp hω' with rfl | himg
    · exact absurd hwk hne_k
    · obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp himg; exact congr_arg _ (huniq ω hω hwk)
  · rintro ω' hω' hne' hsh'; rw [sharesAllButOneCoord_iff, Nat.add_sub_cancel] at hsh'
    have ht : ∀ (b : Fin 2) (x : TensorGrid n) (m : Fin d),
        (extCons b x m.succ = extCons 0 γ m.succ) = (x m = γ m) := fun _ _ _ ↦ rfl
    rcases Finset.mem_insert.mp hω' with rfl | himg
    · have h0 : (if extCons (n := n) 1 α₀ 0 = extCons (n := n) 0 γ 0 then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd (congr_arg Fin.val h) (by decide : (1 : Fin 2).1 ≠ 0)
      rw [Finset.card_filter, Fin.sum_univ_succ, h0, zero_add] at hsh'
      simp only [ht, ← Finset.card_filter] at hsh'
      have hle := Finset.card_le_card (show (Finset.univ.filter fun m : Fin d ↦ α₀ m = γ m) ⊆
        Finset.univ.erase k from fun m hm ↦ Finset.mem_erase.mpr
          ⟨by rintro rfl; exact hne_k (Finset.mem_filter.mp hm).2, Finset.mem_univ m⟩)
      simp only [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin] at hle
      have := Fin.pos k; omega
    · obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp himg
      have h00 : (if extCons (n := n) 0 ω 0 = extCons (n := n) 0 γ 0 then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [Finset.card_filter, Fin.sum_univ_succ, h00] at hsh'
      simp only [ht, ← Finset.card_filter] at hsh'
      exact hnosh ω hω (fun h ↦ hne' (congr_arg (extCons (n := n) 0) h))
        (sharesAllButOneCoord_iff.mpr (by omega))
private lemma sr_spokeLift {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    {α₀ : TensorGrid n} (hα₀ : α₀ ∈ Ω) (hSR : SatisfiesSRProp Ω) :
    SatisfiesSRProp (spokeLift Ω α₀) := satisfiesSRProp_iff.mpr <| forall_spokeLift hα₀
  (fun _ ↦ .base) (fun α ↦ InSRProp.recOn (satisfiesSRProp_iff.mp hSR α) (fun h ↦ .base (mem_sl h))
    fun hsq ha hb _ ih ↦ .step (isSquare_extCons hsq) (mem_sl ha) (mem_sl hb) ih)
  fun _ _ _ _ hsq ha hb hδ ↦ .step hsq ha hb hδ
private lemma s_spokeLift {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    {α₀ : TensorGrid n} (hα₀ : α₀ ∈ Ω) (hS : SatisfiesSProp Ω) :
    SatisfiesSProp (spokeLift Ω α₀) := satisfiesSProp_iff.mpr <| forall_spokeLift hα₀
  (fun _ ↦ .base) (fun α ↦ InSProp.recOn (satisfiesSProp_iff.mp hS α) (fun h ↦ .base (mem_sl h))
    fun hsq _ _ _ i1 i2 i3 ↦ .step (isSquare_extCons hsq) i1 i2 i3)
  fun _ _ _ _ hsq ha hb hδ ↦ .step hsq (.base ha) hδ (.base hb)
private lemma gs_spokeLift {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    {α₀ : TensorGrid n} (hα₀ : α₀ ∈ Ω) (hGS : SatisfiesGSProp Ω) :
    SatisfiesGSProp (spokeLift Ω α₀) := satisfiesGSProp_iff.mpr <| forall_spokeLift hα₀
  (fun _ ↦ .base) (fun α ↦ InGSProp.recOn (satisfiesGSProp_iff.mp hGS α) (fun h ↦ .base (mem_sl h))
    fun hsq _ _ _ i1 i2 i3 ↦ .step (isGS_extCons hsq) i1 i2 i3)
  fun _ _ _ _ hsq ha hb hδ ↦ .step hsq.isGeneralizedSquare (.base ha) hδ (.base hb)
private lemma hge_ext {r : ℕ} {n : Fin r → ℕ} (hn : ∀ k, 2 ≤ n k) :
    ∀ k : Fin (r + 1), 2 ≤ extDim n k
  | ⟨0, _⟩ => le_rfl | ⟨k + 1, hk⟩ => hn ⟨k, Nat.lt_of_succ_lt_succ hk⟩
private lemma hmem_ur {r : ℕ} {n : Fin r → ℕ} (hr0 : 0 < r) (hn : ∀ k, 2 ≤ n k)
    {Ω : Finset (TensorGrid n)} (hUR : SatisfiesUniqueRecovery Ω) : ∃ α₀, α₀ ∈ Ω :=
  let ⟨α₀, hα₀, _⟩ := coversAllModes_iff.mp (coversAllModes_of_satisfiesUniqueRecovery
    (fun k ↦ Nat.zero_lt_of_lt (hn k)) hUR) ⟨0, hr0⟩ ⟨0, Nat.zero_lt_of_lt (hn ⟨0, hr0⟩)⟩
  ⟨α₀, hα₀⟩
end SL

/-- Strictness of all four propagation implications for every tensor order `d ≥ 3`. -/
theorem propagation_strict_for_ge_three {d : ℕ} (hd : 3 ≤ d) :
    (∃ (n : Fin d → ℕ) (Ω : Finset (TensorGrid n)),
      (∀ k : Fin d, 2 ≤ n k) ∧ SatisfiesSRProp Ω ∧ ¬ SatisfiesAProp Ω) ∧
    (∃ (n : Fin d → ℕ) (Ω : Finset (TensorGrid n)),
      (∀ k : Fin d, 2 ≤ n k) ∧ SatisfiesSProp Ω ∧ ¬ SatisfiesSRProp Ω) ∧
    (∃ (n : Fin d → ℕ) (Ω : Finset (TensorGrid n)),
      (∀ k : Fin d, 2 ≤ n k) ∧ SatisfiesGSProp Ω ∧ ¬ SatisfiesSProp Ω) ∧
    (∃ (n : Fin d → ℕ) (Ω : Finset (TensorGrid n)),
      (∀ k : Fin d, 2 ≤ n k) ∧ SatisfiesUniqueRecovery Ω ∧ ¬ SatisfiesGSProp Ω) := by
  have h1 : ∃ (n : Fin d → ℕ) (Ω : Finset (TensorGrid n)),
      (∀ k, 2 ≤ n k) ∧ SatisfiesSRProp Ω ∧ HasIsolatedCoord Ω := by
    induction d, hd using Nat.le_induction with
    | base =>
      exact ⟨![2,2,2], example1Mask, by decide, satisfiesSRProp_example1Mask,
        hasIsolatedCoord_example1Mask⟩
    | succ r _ ih =>
      obtain ⟨n', Ω', hn', hSR', hiso'⟩ := ih
      obtain ⟨α₀, hα₀, hiso⟩ := hasIso_spokeLift hiso'
      exact ⟨extDim n', spokeLift Ω' α₀, hge_ext hn', sr_spokeLift hα₀ hSR', hiso⟩
  have h2 : ∃ (n : Fin d → ℕ) (Ω : Finset (TensorGrid n)),
      (∀ k, 2 ≤ n k) ∧ SatisfiesSProp Ω ∧ ¬ SatisfiesSRProp Ω := by
    clear h1
    induction d, hd using Nat.le_induction with
    | base =>
      exact ⟨![3,4,3], example4MaskProp, by decide, satisfiesSProp_example4MaskProp,
        not_satisfiesSRProp_example4MaskProp⟩
    | succ r hr ih =>
      obtain ⟨n', Ω', hn', hS', hnSR'⟩ := ih; have hr0 : 0 < r := by omega
      obtain ⟨α₀, hα₀⟩ := hmem_ur hr0 hn' (hS'.satisfiesGSProp.satisfiesUniqueRecovery hr0
        fun k ↦ Nat.zero_lt_of_lt (hn' k))
      exact ⟨extDim n', spokeLift Ω' α₀, hge_ext hn', s_spokeLift hα₀ hS', fun h ↦ hnSR' <|
        satisfiesSRProp_iff.mpr fun α ↦ inSRProp_tail hα₀ (satisfiesSRProp_iff.mp h (extCons 0 α))⟩
  have h3 : ∃ (n : Fin d → ℕ) (Ω : Finset (TensorGrid n)),
      (∀ k, 2 ≤ n k) ∧ SatisfiesGSProp Ω ∧ ¬ SatisfiesSProp Ω := by
    clear h1 h2
    induction d, hd using Nat.le_induction with
    | base =>
      exact ⟨![3,3,2], example2Mask, by decide, satisfiesGSProp_example2Mask,
        not_satisfiesSProp_example2Mask⟩
    | succ r hr ih =>
      obtain ⟨n', Ω', hn', hGS', hnS'⟩ := ih; have hr0 : 0 < r := by omega
      obtain ⟨α₀, hα₀⟩ := hmem_ur hr0 hn' (hGS'.satisfiesUniqueRecovery hr0
        fun k ↦ Nat.zero_lt_of_lt (hn' k))
      exact ⟨extDim n', spokeLift Ω' α₀, hge_ext hn', gs_spokeLift hα₀ hGS', fun h ↦ hnS' <|
        satisfiesSProp_iff.mpr fun α ↦ inSProp_tail hα₀ (satisfiesSProp_iff.mp h (extCons 0 α))⟩
  have h4 : ∃ (n : Fin d → ℕ) (Ω : Finset (TensorGrid n)),
      (∀ k, 2 ≤ n k) ∧ SatisfiesUniqueRecovery Ω ∧ ¬ SatisfiesGSProp Ω := by
    clear h1 h2 h3
    induction d, hd using Nat.le_induction with
    | base =>
      exact ⟨![6,6,6], example3RepairedMask, by decide,
        satisfiesUniqueRecovery_example3RepairedMask, not_satisfiesGSProp_example3RepairedMask⟩
    | succ r hr ih =>
      obtain ⟨n', Ω', hn', hUR', hnGS'⟩ := ih; have hr0 : 0 < r := by omega
      obtain ⟨α₀, hα₀⟩ := hmem_ur hr0 hn' hUR'
      exact ⟨extDim n', spokeLift Ω' α₀, hge_ext hn', ur_spokeLift hr0 hn' hα₀ hUR', fun h ↦
        hnGS' <| satisfiesGSProp_iff.mpr fun α ↦
          inGSProp_tail hα₀ (satisfiesGSProp_iff.mp h (extCons 0 α))⟩
  obtain ⟨n₁, Ω₁, hn₁, hSR₁, hiso₁⟩ := h1
  exact ⟨⟨n₁, Ω₁, hn₁, hSR₁, not_satisfiesAProp_of_hasIsolatedCoord hiso₁⟩, h2, h3, h4⟩

/-! ### 4. Equivalence of propagation, unique recovery, and graph connectivity for $d = 2$ -/
section MatrixEq
variable {n : Fin 2 → ℕ}
/-- Unique recovery implies `maskBipartiteGraph Ω` connectivity for $d = 2$. -/
theorem connected_maskBipartiteGraph_of_satisfiesUniqueRecovery (hn : ∀ k : Fin 2, 0 < n k)
    {Ω : Finset (TensorGrid n)} (hUR : SatisfiesUniqueRecovery Ω) :
    (maskBipartiteGraph Ω).Connected := by
  classical
  let G := maskBipartiteGraph Ω; let u₀ : Fin (n 0) ⊕ Fin (n 1) := .inl ⟨0, hn 0⟩
  let sgn : Fin (n 0) ⊕ Fin (n 1) → ℝ := fun v ↦ if G.Reachable u₀ v then 1 else -1
  let u : (k : Fin 2) → Fin (n k) → ℝ | 0 => fun i ↦ sgn (.inl i) | 1 => fun j ↦ sgn (.inr j)
  have hmul : ∀ i j, Matrix.outerProd u (matrixPair i j) = sgn (.inl i) * sgn (.inr j) :=
    fun i j ↦ by rw [Matrix.outerProd_apply, Fin.prod_univ_two, matrixPair_zero, matrixPair_one]
  have hu00 : sgn u₀ = 1 := by simp [sgn]
  have hcomp_u : IsExactCompletion Ω (fun _ ↦ 1) (Matrix.outerProd u) := by
    rw [isExactCompletion_iff, isRankOneTensor_iff]; refine ⟨⟨fun h0 ↦ ?_, ⟨u, rfl⟩⟩, fun α ↦ ?_⟩
    · have hv := congr_fun h0 (matrixPair ⟨0, hn 0⟩ ⟨0, hn 1⟩)
      rw [hmul, hu00, one_mul, Pi.zero_apply] at hv; simp only [sgn] at hv
      split_ifs at hv <;> norm_num at hv
    · have hadj : G.Adj (.inl (α.1 0)) (.inr (α.1 1)) :=
        (maskBipartiteGraph_adj_inl_inr Ω _ _).mpr ((matrixPair_eta α.1).symm ▸ α.2)
      have hiff : G.Reachable u₀ (.inl (α.1 0)) ↔ G.Reachable u₀ (.inr (α.1 1)) :=
        ⟨(·.trans hadj.reachable), (·.trans hadj.symm.reachable)⟩
      rw [← matrixPair_eta α.1, hmul]; simp only [sgn]
      by_cases hr : G.Reachable u₀ (.inl (α.1 0)) <;> simp [hr, hiff.mp, mt hiff.mpr]
  have hcomp_1 : IsExactCompletion Ω (fun _ ↦ 1) (Matrix.outerProd fun _ _ ↦ 1) :=
    isExactCompletion_iff.mpr ⟨isRankOneTensor_iff.mpr ⟨fun h0 ↦ by
      simpa using congr_fun h0 (matrixPair ⟨0, hn 0⟩ ⟨0, hn 1⟩), ⟨fun _ _ ↦ 1, rfl⟩⟩,
      fun _ ↦ by simp⟩
  have heq := satisfiesUniqueRecovery_iff.mp hUR (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    (Matrix.outerProd u) _ hcomp_u hcomp_1
  have hr_inr : ∀ j, G.Reachable u₀ (.inr j) := fun j ↦ by_contra fun hn1 ↦ by
    have hj := congr_fun heq (matrixPair ⟨0, hn 0⟩ j)
    rw [hmul, hu00, one_mul, Matrix.outerProd_apply, Finset.prod_const_one] at hj
    simp [sgn, hn1] at hj; norm_num at hj
  have hr_inl : ∀ i, G.Reachable u₀ (.inl i) := fun i ↦ by_contra fun hn0 ↦ by
    have hi := congr_fun heq (matrixPair i ⟨0, hn 1⟩)
    rw [hmul, Matrix.outerProd_apply, Finset.prod_const_one] at hi
    simp [sgn, hr_inr ⟨0, hn 1⟩, hn0] at hi; norm_num at hi
  let _ : Nonempty (Fin (n 0) ⊕ Fin (n 1)) := ⟨u₀⟩
  let hr : ∀ v, G.Reachable u₀ v | .inl i => hr_inl i | .inr j => hr_inr j
  exact ⟨fun x y ↦ (hr x).symm.trans (hr y)⟩
private lemma exists_adj_boundary {V : Type*} {G : SimpleGraph V} {S : Set V} {x z : V}
    (w : G.Walk x z) (hx : x ∈ S) (hz : z ∉ S) : ∃ u y : V, G.Adj u y ∧ u ∈ S ∧ y ∉ S := by
  classical
  induction w with
  | nil => exact absurd hx hz
  | @cons a b _ hab _ ih => exact if hb : b ∈ S then ih hb hz else ⟨a, b, hab, hx, hb⟩
private lemma sh_of_ne_coord {α β : TensorGrid n} (hne : α ≠ β) (hc : α 0 = β 0 ∨ α 1 = β 1) :
    SharesAllButOneCoord α β := by
  classical
  rw [sharesAllButOneCoord_iff, Finset.card_filter, Fin.sum_univ_two]
  have : ¬ (α 0 = β 0 ∧ α 1 = β 1) :=
    fun ⟨h0, h1⟩ ↦ hne (by rw [← matrixPair_eta α, ← matrixPair_eta β, h0, h1])
  by_cases h0 : α 0 = β 0 <;> by_cases h1 : α 1 = β 1 <;> simp_all
/-- Connectivity of `maskBipartiteGraph Ω` implies axes propagation for $d = 2$. -/
theorem satisfiesAProp_of_connected_maskBipartiteGraph (hn : ∀ k : Fin 2, 0 < n k)
    {Ω : Finset (TensorGrid n)} (hconn : (maskBipartiteGraph Ω).Connected) :
    SatisfiesAProp Ω := by
  classical
  let G := maskBipartiteGraph Ω; let V := Fin (n 0) ⊕ Fin (n 1)
  obtain ⟨_, y₀, hadj₀, rfl, _⟩ := exists_adj_boundary
    (hconn (.inl ⟨0, hn 0⟩) (.inr ⟨0, hn 1⟩)).some (Set.mem_singleton _)
    fun h ↦ Sum.inl_ne_inr (Set.mem_singleton_iff.mp h).symm
  obtain ⟨j₀, hα₀⟩ : ∃ j₀ : Fin (n 1), matrixPair ⟨0, hn 0⟩ j₀ ∈ Ω := match y₀, hadj₀ with
    | .inl _, h => False.elim (maskBipartiteGraph_not_adj_inl_inl Ω _ _ h)
    | .inr j, h => ⟨j, (maskBipartiteGraph_adj_inl_inr Ω _ j).mp h⟩
  let vis : ∀ {p : ℕ}, (Fin p → TensorGrid n) → Finset V := fun seq ↦
    Finset.univ.filter fun v ↦ ∃ k, v = .inl (seq k 0) ∨ v = .inr (seq k 1)
  suffices ∀ rem p (seq : Fin p → TensorGrid n), 0 < p → (∀ k, seq k ∈ Ω) →
      IsStronglyConnectedSeq seq → Fintype.card V - (vis seq).card = rem → SatisfiesAProp Ω from
    this _ 1 (fun _ ↦ matrixPair ⟨0, hn 0⟩ j₀) Nat.one_pos (fun _ ↦ hα₀)
      (isStronglyConnectedSeq_iff.mpr fun _ hk ↦ by omega) rfl
  intro rem; induction rem using Nat.strong_induction_on with | ind rem ih =>
    intro p seq hp hseqΩ hstr hrem
    by_cases huniv : vis seq = Finset.univ
    · refine satisfiesAProp_iff.mpr ⟨p, seq, hseqΩ, hstr, coversCoordinates_iff.mpr fun m v ↦ ?_⟩
      fin_cases m
      · obtain ⟨k, h | h⟩ := (Finset.mem_filter.mp
          (huniv ▸ Finset.mem_univ (Sum.inl v : V))).2
        · exact ⟨k, (Sum.inl.inj h).symm⟩
        · exact absurd h Sum.inl_ne_inr
      · obtain ⟨k, h | h⟩ := (Finset.mem_filter.mp
          (huniv ▸ Finset.mem_univ (Sum.inr v : V))).2
        · exact absurd h Sum.inr_ne_inl
        · exact ⟨k, (Sum.inr.inj h).symm⟩
    · obtain ⟨z, hz⟩ : ∃ z : V, z ∉ vis seq := by
        by_contra hall; push Not at hall; exact huniv (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨u, y, hadj, hu_in, hy_out⟩ := exists_adj_boundary (G := G) (S := (vis seq : Set V))
        (hconn _ z).some (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨0, hp⟩, Or.inl rfl⟩⟩) hz
      obtain ⟨α_new, hα_newΩ, i₀, hsh_new, hy_new⟩ : ∃ α_new ∈ Ω, ∃ i₀ : Fin p,
          SharesAllButOneCoord α_new (seq i₀) ∧ (y = .inl (α_new 0) ∨ y = .inr (α_new 1)) := by
        obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hu_in).2
        rcases u with i | j <;> rcases y with i' | j'
        · exact absurd hadj (maskBipartiteGraph_not_adj_inl_inl Ω _ _)
        · rcases hi₀ with hi₀ | hi₀; swap; · exact absurd hi₀ Sum.inl_ne_inr
          exact ⟨matrixPair i j', (maskBipartiteGraph_adj_inl_inr Ω i j').mp hadj, i₀,
            sh_of_ne_coord (fun he ↦ hy_out <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨i₀, Or.inr (congr_arg _ (by simpa using congr_fun he 1))⟩⟩)
              (Or.inl ((matrixPair_zero i j').trans (Sum.inl.inj hi₀))),
            Or.inr (congr_arg Sum.inr (matrixPair_one i j').symm)⟩
        · rcases hi₀ with hi₀ | hi₀; · exact absurd hi₀ Sum.inr_ne_inl
          exact ⟨matrixPair i' j, (maskBipartiteGraph_adj_inr_inl Ω j i').mp hadj, i₀,
            sh_of_ne_coord (fun he ↦ hy_out <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨i₀, Or.inl (congr_arg _ (by simpa using congr_fun he 0))⟩⟩)
              (Or.inr ((matrixPair_one i' j).trans (Sum.inr.inj hi₀))),
            Or.inl (congr_arg Sum.inl (matrixPair_zero i' j).symm)⟩
        · exact absurd hadj (maskBipartiteGraph_not_adj_inr_inr Ω _ _)
      let seq' : Fin (p + 1) → TensorGrid n := Fin.snoc seq α_new
      have hcard_lt : (vis seq).card < (vis seq').card := by
        have hc := Finset.card_le_card (show insert y (vis seq) ⊆ vis seq' from fun w hw ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_insert.mp hw).elim
            (fun h ↦ ⟨Fin.last p, by simpa [seq', h] using hy_new⟩)
            fun ho ↦ let ⟨k, hk⟩ := (Finset.mem_filter.mp ho).2
              ⟨k.castSucc, by simpa [seq'] using hk⟩⟩)
        rwa [Finset.card_insert_of_notMem hy_out, Nat.add_one_le_iff] at hc
      have hle_univ : (vis seq').card ≤ Fintype.card V :=
        (Finset.card_le_univ _).trans_eq Finset.card_univ.symm
      refine ih _ (by omega) (p + 1) seq' (Nat.succ_pos p) (Fin.lastCases
          (by simpa [seq'] using hα_newΩ) fun k ↦ by simpa [seq'] using hseqΩ k)
        (isStronglyConnectedSeq_iff.mpr <| Fin.lastCases
          (fun _ ↦ ⟨i₀.castSucc, Fin.castSucc_lt_last i₀, by simpa [seq'] using hsh_new⟩)
          fun k hk ↦ let ⟨i, hik, hsh⟩ := isStronglyConnectedSeq_iff.mp hstr k hk
            ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hik, by simpa [seq'] using hsh⟩) rfl
/-- Equivalence of propagation conditions, unique recovery, and graph connectivity for $d = 2$. -/
theorem matrix_propagation_tfae (hn : ∀ k : Fin 2, 0 < n k) (Ω : Finset (TensorGrid n)) :
    List.TFAE [SatisfiesAProp Ω, SatisfiesSRProp Ω, SatisfiesSProp Ω, SatisfiesGSProp Ω,
      SatisfiesUniqueRecovery Ω, (maskBipartiteGraph Ω).Connected] := by
  tfae_have 1 → 2 := SatisfiesAProp.satisfiesSRProp (by decide) hn
  tfae_have 2 → 3 := SatisfiesSRProp.satisfiesSProp
  tfae_have 3 → 4 := SatisfiesSProp.satisfiesGSProp
  tfae_have 4 → 5 := SatisfiesGSProp.satisfiesUniqueRecovery (by decide) hn
  tfae_have 5 → 6 := connected_maskBipartiteGraph_of_satisfiesUniqueRecovery hn
  tfae_have 6 → 1 := satisfiesAProp_of_connected_maskBipartiteGraph hn; tfae_finish
/-- Unique recovery is equivalent to `maskBipartiteGraph Ω` connectivity for $d = 2$. -/
theorem satisfiesUniqueRecovery_iff_connected_maskBipartiteGraph (hn : ∀ k : Fin 2, 0 < n k)
    (Ω : Finset (TensorGrid n)) : SatisfiesUniqueRecovery Ω ↔ (maskBipartiteGraph Ω).Connected :=
  (matrix_propagation_tfae hn Ω).out 5 6
/-- Axes propagation is equivalent to unique recovery for $d = 2$ and positive mode sizes. -/
theorem satisfiesAProp_iff_satisfiesUniqueRecovery_of_two (hn : ∀ k : Fin 2, 0 < n k)
    (Ω : Finset (TensorGrid n)) : SatisfiesAProp Ω ↔ SatisfiesUniqueRecovery Ω :=
  (matrix_propagation_tfae hn Ω).out 1 5
/-- Square-restricted propagation is equivalent to unique recovery for $d = 2$. -/
theorem satisfiesSRProp_iff_satisfiesUniqueRecovery_of_two (hn : ∀ k : Fin 2, 0 < n k)
    (Ω : Finset (TensorGrid n)) : SatisfiesSRProp Ω ↔ SatisfiesUniqueRecovery Ω :=
  (matrix_propagation_tfae hn Ω).out 2 5
/-- Square propagation is equivalent to unique recovery for $d = 2$ and positive mode sizes. -/
theorem satisfiesSProp_iff_satisfiesUniqueRecovery_of_two (hn : ∀ k : Fin 2, 0 < n k)
    (Ω : Finset (TensorGrid n)) : SatisfiesSProp Ω ↔ SatisfiesUniqueRecovery Ω :=
  (matrix_propagation_tfae hn Ω).out 3 5
/-- Generalized-square propagation is equivalent to unique recovery for $d = 2$. -/
theorem satisfiesGSProp_iff_satisfiesUniqueRecovery_of_two (hn : ∀ k : Fin 2, 0 < n k)
    (Ω : Finset (TensorGrid n)) : SatisfiesGSProp Ω ↔ SatisfiesUniqueRecovery Ω :=
  (matrix_propagation_tfae hn Ω).out 4 5
end MatrixEq
end Papers.arxiv_2511_06062
