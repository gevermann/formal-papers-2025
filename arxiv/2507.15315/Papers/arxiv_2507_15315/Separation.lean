module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "On
   Repetitive Finite Automata with Translucent Words", arXiv:2507.15315,
   https://arxiv.org/abs/2507.15315, DOI: https://doi.org/10.4204/EPTCS.422.5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15315.Defs
public import Papers.arxiv_2507_15315.Semilinear

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Separating `RDFAwtw` from `RNFAwtw` (and `DFAwtw` from `NFAwtw`)

Formalizes Section 3 (and the Section 1 non-repetitive consequences) of František Mráz and
Friedrich Otto, *On Repetitive Finite Automata with Translucent Words* (`arXiv:2507.15315`):

* `Papers.arxiv_2507_15315.thmLveeNotInRDFAwtw`: Theorem `ThmLveeNotInRDFAwtw`
  (`main.tex:656-658`), showing `L_∨ ∉ L(RDFAwtw)`.
* `Papers.arxiv_2507_15315.thmLvee`: Theorem `ThmLvee` (`main.tex:402-404`),
  showing `L_∨ ∉ L(DFAwtw)`.
* `Papers.arxiv_2507_15315.corDFAwtwInNFAwtw`: Corollary `CorDFAwtwInNFAwtw`
  (`main.tex:408-410`), showing `L(DFAwtw) ⊂ L(NFAwtw)`.
* `Papers.arxiv_2507_15315.corSepRDFAwtwFromRNFAwtw`: Corollary `CorSepRDFAwtwFromRNFAwtw`
  (`main.tex:799-801`), showing `L(RDFAwtw) ⊂ L(RNFAwtw)`.
-/

public section

namespace Papers.arxiv_2507_15315

open scoped Computability

/-! ### Prefix-code analysis on words of the form `a^X b^Y` -/

private abbrev abWord (x y : ℕ) : List BinChar :=
  List.replicate x .a ++ List.replicate y .b

private theorem abWord_mem_langVee_eq (n : ℕ) : abWord n n ∈ langVee := by
  rw [mem_langVee_iff]
  refine ⟨n, ?_, Or.inl ?_⟩
  · simp only [abWord, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
      show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true, add_zero]
  · simp only [abWord, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
      show (BinChar.a == BinChar.b) = false by rfl, Bool.false_eq_true, zero_add]

private theorem abWord_mem_langVee_double (n : ℕ) : abWord n (2 * n) ∈ langVee := by
  rw [mem_langVee_iff]
  refine ⟨n, ?_, Or.inr ?_⟩
  · simp only [abWord, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
      show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true, add_zero]
  · simp only [abWord, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
      show (BinChar.a == BinChar.b) = false by rfl, Bool.false_eq_true, zero_add]

private theorem abWord_mem_langVee_iff (x y : ℕ) :
    abWord x y ∈ langVee ↔ y = x ∨ y = 2 * x := by
  rw [mem_langVee_iff]
  have ha : (abWord x y).count .a = x := by
    simp only [abWord, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
      show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true, add_zero]
  have hb : (abWord x y).count .b = y := by
    simp only [abWord, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
      show (BinChar.a == BinChar.b) = false by rfl, Bool.false_eq_true, zero_add]
  rw [ha, hb]
  constructor
  · rintro ⟨n, rfl, h⟩; exact h
  · intro h; exact ⟨x, rfl, h⟩

private theorem subword_of_abWord {u v : List BinChar} {x y : ℕ}
    (h : u ++ v = abWord x y) :
    (∃ p, u = List.replicate p .a ∧ v = abWord (x - p) y ∧ p ≤ x) ∨
    (∃ q, u = abWord x q ∧ v = List.replicate (y - q) .b ∧ q ≤ y) := by
  by_cases hle : u.length ≤ x
  · left
    refine ⟨u.length, ?_, ?_, hle⟩
    · have ht := congrArg (List.take u.length) h
      rw [List.take_left, abWord, List.take_append_of_le_length (by simp; omega),
        List.take_replicate, Nat.min_eq_left hle] at ht
      exact ht
    · have hd := congrArg (List.drop u.length) h
      rw [List.drop_left, abWord, List.drop_append_of_le_length (by simp; omega),
        List.drop_replicate] at hd
      exact hd
  · right
    have hlt : x ≤ u.length := by omega
    have htot := congrArg List.length h
    simp only [abWord, List.length_append, List.length_replicate] at htot
    refine ⟨u.length - x, ?_, ?_, by omega⟩
    · have ht := congrArg (List.take u.length) h
      rw [List.take_left, abWord, List.take_append, List.take_of_length_le (by simp; omega),
        List.length_replicate, List.take_replicate, Nat.min_eq_left (by omega)] at ht
      exact ht
    · have hd := congrArg (List.drop u.length) h
      rw [List.drop_left, abWord, List.drop_append,
        List.drop_of_length_le (by simp; omega), List.nil_append, List.length_replicate,
        List.drop_replicate] at hd
      exact hd

private theorem factor_abWord {C : Language BinChar} (hC : IsPrefixCode C) :
    ∀ (S : List (List BinChar)), (∀ w ∈ S, w ∈ C) →
      ∀ (x y : ℕ), S.flatten = abWord x y →
        ∃ (ps : List ℕ) (mid : Option (ℕ × ℕ)) (qs : List ℕ),
          (∀ p ∈ ps, 1 ≤ p ∧ List.replicate p .a ∈ C) ∧
          (∀ rs, mid = some rs → 1 ≤ rs.1 ∧ 1 ≤ rs.2 ∧ abWord rs.1 rs.2 ∈ C) ∧
          (∀ q ∈ qs, 1 ≤ q ∧ List.replicate q .b ∈ C) ∧
          x = ps.sum + (mid.map Prod.fst).getD 0 ∧
          y = (mid.map Prod.snd).getD 0 + qs.sum := by
  intro S
  induction S with
  | nil =>
    intro _ x y h
    simp only [List.flatten_nil] at h
    have hx : x = 0 := by
      have := congrArg List.length h; simp [abWord] at this; omega
    have hy : y = 0 := by
      have := congrArg List.length h; simp [abWord] at this; omega
    exact ⟨[], none, [], by simp, by simp, by simp, by simp [hx], by simp [hy]⟩
  | cons w S' ih =>
    intro hS x y h
    rw [List.flatten_cons] at h
    have hwC : w ∈ C := hS w List.mem_cons_self
    have hS' : ∀ z ∈ S', z ∈ C := fun z hz ↦ hS z (List.mem_cons_of_mem w hz)
    have hwne : w ≠ [] := hC.ne_nil hwC
    rcases subword_of_abWord h with ⟨p, hw, hrest, hpx⟩ | ⟨q, hw, hrest, hqy⟩
    · have hp1 : 1 ≤ p := by
        cases p with
        | zero => rw [List.replicate_zero] at hw; exact absurd hw hwne
        | succ _ => omega
      obtain ⟨ps, mid, qs, hps, hmid, hqs, hx, hy⟩ := ih hS' (x - p) y hrest
      refine ⟨p :: ps, mid, qs, ?_, hmid, hqs, ?_, hy⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact ⟨hp1, hw ▸ hwC⟩
        · exact hps r hmem
      · simp only [List.sum_cons]; omega
    · have hS'b : ∀ z ∈ S', ∃ q', 1 ≤ q' ∧ z = List.replicate q' .b := by
        intro z hz
        have hlen_z : z ≠ [] := hC.ne_nil (hS' z hz)
        have hsub : ∀ ch ∈ z, ch = BinChar.b := by
          intro ch hch
          have hmem : ch ∈ List.replicate (y - q) BinChar.b := by
            rw [← hrest]; exact List.mem_flatten.mpr ⟨z, hz, hch⟩
          exact (List.mem_replicate.mp hmem).2
        refine ⟨z.length, List.length_pos_iff.mpr hlen_z,
          List.eq_replicate_iff.mpr ⟨rfl, hsub⟩⟩
      have hqs_ex : ∃ qs : List ℕ, (∀ q' ∈ qs, 1 ≤ q' ∧ List.replicate q' .b ∈ C) ∧
          qs.sum = y - q := by
        refine ⟨S'.map List.length, ?_, ?_⟩
        · intro q' hq'
          rcases List.mem_map.mp hq' with ⟨z, hz, rfl⟩
          obtain ⟨d, hd1, hzd⟩ := hS'b z hz
          have hlen : z.length = d := by rw [hzd, List.length_replicate]
          rw [hlen]
          exact ⟨hd1, hzd ▸ hS' z hz⟩
        · have := congrArg List.length hrest
          rw [List.length_flatten, List.length_replicate] at this
          exact this
      rcases hqs_ex with ⟨qs, hqs, hqsum⟩
      cases x with
      | zero =>
        have hq1 : 1 ≤ q := by
          cases q with
          | zero =>
            rw [abWord, List.replicate_zero, List.replicate_zero, List.nil_append] at hw
            exact absurd hw hwne
          | succ _ => omega
        have hw_b : w = List.replicate q .b := by simpa [abWord] using hw
        refine ⟨[], none, q :: qs, by simp, by simp, ?_, by simp, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact ⟨hq1, hw_b ▸ hwC⟩
          · exact hqs r hmem
        · simp only [Option.map_none, Option.getD_none, zero_add, List.sum_cons]; omega
      | succ x' =>
        cases q with
        | zero =>
          have hw_a : w = List.replicate (x' + 1) .a := by simpa [abWord] using hw
          refine ⟨[x' + 1], none, qs, ?_, by simp, hqs, by simp, by simp [hqsum]⟩
          intro r hr
          have : r = x' + 1 := List.mem_singleton.mp hr
          subst this
          exact ⟨by omega, hw_a ▸ hwC⟩
        | succ q' =>
          refine ⟨[], some (x' + 1, q' + 1), qs, by simp, ?_, hqs, by simp, ?_⟩
          · intro rs hrs
            cases hrs
            exact ⟨by omega, by omega, hw ▸ hwC⟩
          · simp only [Option.map_some, Option.getD_some]; omega

private theorem prefixCode_pure_a_unique {C : Language BinChar} (hC : IsPrefixCode C)
    {p₁ p₂ : ℕ} (h₁ : List.replicate p₁ .a ∈ C) (h₂ : List.replicate p₂ .a ∈ C) : p₁ = p₂ := by
  rcases le_total p₁ p₂ with hle | hle
  · have hpref : List.replicate p₁ BinChar.a <+: List.replicate p₂ BinChar.a :=
      ⟨List.replicate (p₂ - p₁) .a, by rw [← List.replicate_add, Nat.add_sub_cancel' hle]⟩
    have := congrArg List.length (hC.eq_of_isPrefix h₁ h₂ hpref)
    simpa using this
  · have hpref : List.replicate p₂ BinChar.a <+: List.replicate p₁ BinChar.a :=
      ⟨List.replicate (p₁ - p₂) .a, by rw [← List.replicate_add, Nat.add_sub_cancel' hle]⟩
    have := congrArg List.length (hC.eq_of_isPrefix h₂ h₁ hpref)
    simpa using this.symm

private theorem prefixCode_pure_b_unique {C : Language BinChar} (hC : IsPrefixCode C)
    {q₁ q₂ : ℕ} (h₁ : List.replicate q₁ .b ∈ C) (h₂ : List.replicate q₂ .b ∈ C) : q₁ = q₂ := by
  rcases le_total q₁ q₂ with hle | hle
  · have hpref : List.replicate q₁ BinChar.b <+: List.replicate q₂ BinChar.b :=
      ⟨List.replicate (q₂ - q₁) .b, by rw [← List.replicate_add, Nat.add_sub_cancel' hle]⟩
    have := congrArg List.length (hC.eq_of_isPrefix h₁ h₂ hpref)
    simpa using this
  · have hpref : List.replicate q₂ BinChar.b <+: List.replicate q₁ BinChar.b :=
      ⟨List.replicate (q₁ - q₂) .b, by rw [← List.replicate_add, Nat.add_sub_cancel' hle]⟩
    have := congrArg List.length (hC.eq_of_isPrefix h₂ h₁ hpref)
    simpa using this.symm

private theorem prefixCode_mixed_lt_pure_a {C : Language BinChar} (hC : IsPrefixCode C)
    {i₀ r s : ℕ} (hi : List.replicate i₀ .a ∈ C) (hm : abWord r s ∈ C) (hs : 1 ≤ s) :
    r < i₀ := by
  by_contra hge
  have hle : i₀ ≤ r := by omega
  have hpref : List.replicate i₀ BinChar.a <+: abWord r s :=
    ⟨List.replicate (r - i₀) .a ++ List.replicate s .b, by
      rw [abWord, ← List.append_assoc, ← List.replicate_add, Nat.add_sub_cancel' hle]⟩
  have heq := hC.eq_of_isPrefix hi hm hpref
  have hcb := congrArg (List.count BinChar.b) heq
  simp only [abWord, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
    show (BinChar.a == BinChar.b) = false by rfl, Bool.false_eq_true, zero_add] at hcb
  omega

private theorem prefixCode_mixed_unique_b {C : Language BinChar} (hC : IsPrefixCode C)
    {r s₁ s₂ : ℕ} (h₁ : abWord r s₁ ∈ C) (h₂ : abWord r s₂ ∈ C) : s₁ = s₂ := by
  rcases le_total s₁ s₂ with hle | hle
  · have hpref : abWord r s₁ <+: abWord r s₂ :=
      ⟨List.replicate (s₂ - s₁) .b, by
        rw [abWord, abWord, List.append_assoc, ← List.replicate_add, Nat.add_sub_cancel' hle]⟩
    have := congrArg List.length (hC.eq_of_isPrefix h₁ h₂ hpref)
    simp only [abWord, List.length_append, List.length_replicate] at this
    omega
  · have hpref : abWord r s₂ <+: abWord r s₁ :=
      ⟨List.replicate (s₁ - s₂) .b, by
        rw [abWord, abWord, List.append_assoc, ← List.replicate_add, Nat.add_sub_cancel' hle]⟩
    have := congrArg List.length (hC.eq_of_isPrefix h₂ h₁ hpref)
    simp only [abWord, List.length_append, List.length_replicate] at this
    omega

private theorem replicate_mul_mem_kstar {C : Language BinChar} {ch : BinChar} {d : ℕ}
    (hd : List.replicate d ch ∈ C) (k : ℕ) : List.replicate (d * k) ch ∈ C∗ := by
  induction k with
  | zero => rw [Nat.mul_zero, List.replicate_zero]; exact Language.nil_mem_kstar C
  | succ k ih =>
    rw [Nat.mul_succ, List.replicate_add]
    exact append_mem_kstar ih (mem_kstar_of_mem hd)

private theorem sum_eq_mul_of_forall_eq {d : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x = d) :
    l.sum = d * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a = d := h a List.mem_cons_self
    have ht : t.sum = d * t.length := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    rw [List.sum_cons, List.length_cons, ha, ht, Nat.mul_succ, Nat.add_comm]

/-- **Structural Lemma A** (Case 2: `a` unreadable, `b` readable): if no word of `C` starts with
`b`, all words of `C` have length `≤ ℓ`, and for every sufficiently large `X` some `a^X b^s ∈ C*`,
then for ALL `X : ℕ`, there exists `s ≤ ℓ` with `a^X b^s ∈ C*`. -/
private theorem structural_lemma_A {C : Language BinChar} {ℓ M₀ : ℕ}
    (hC : IsPrefixCode C) (hlen : ∀ u ∈ C, u.length ≤ ℓ)
    (hno_b : ∀ u ∈ C, ∀ r, u ≠ .b :: r)
    (hall : ∀ X ≥ M₀, ∃ s, abWord X s ∈ C∗) :
    ∀ X : ℕ, ∃ s ≤ ℓ, abWord X s ∈ C∗ := by
  have hno_pure_b : ∀ q, 1 ≤ q → List.replicate q BinChar.b ∉ C := by
    intro q hq hmem
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    exact hno_b _ hmem (List.replicate q' .b) (List.replicate_succ)
  -- Extract the unique pure `a`-word `a^{i₀} ∈ C` using `X₀ = max M₀ (ℓ + 1)`.
  obtain ⟨s₀, hs₀⟩ := hall (max M₀ (ℓ + 1)) (le_max_left _ _)
  rcases Language.mem_kstar.mp hs₀ with ⟨S₀, hS₀flat, hS₀mem⟩
  obtain ⟨ps₀, mid₀, qs₀, hps₀, hmid₀, _, hx₀, _⟩ :=
    factor_abWord hC S₀ hS₀mem (max M₀ (ℓ + 1)) s₀ hS₀flat.symm
  have hps₀_ne : ps₀ ≠ [] := by
    intro hnil
    rw [hnil, List.sum_nil, zero_add] at hx₀
    cases hmid : mid₀ with
    | none => rw [hmid] at hx₀; simp at hx₀
    | some rs =>
      have hlen_rs := hlen _ (hmid₀ rs hmid).2.2
      simp only [abWord, List.length_append, List.length_replicate] at hlen_rs
      rw [hmid] at hx₀; simp only [Option.map_some, Option.getD_some] at hx₀
      omega
  obtain ⟨i₀, ps₀', rfl⟩ := List.exists_cons_of_ne_nil hps₀_ne
  obtain ⟨hi₀_pos, hi₀_mem⟩ := hps₀ i₀ List.mem_cons_self
  intro X
  let r := X % i₀
  by_cases hr : r = 0
  · refine ⟨0, Nat.zero_le ℓ, ?_⟩
    have hX : X = i₀ * (X / i₀) := by
      have := Nat.div_add_mod X i₀
      omega
    rw [abWord, List.replicate_zero, List.append_nil, hX]
    exact replicate_mul_mem_kstar hi₀_mem (X / i₀)
  · have hr_lt : r < i₀ := Nat.mod_lt X (by omega)
    let X' := (M₀ + 1) * i₀ + r
    obtain ⟨s', hs'⟩ := hall X' (by
      have : 1 * (M₀ + 1) ≤ i₀ * (M₀ + 1) := Nat.mul_le_mul_right (M₀ + 1) hi₀_pos
      dsimp only [X']
      nlinarith)
    rcases Language.mem_kstar.mp hs' with ⟨S', hS'flat, hS'mem⟩
    obtain ⟨ps', mid', qs', hps', hmid', hqs', hx', _⟩ :=
      factor_abWord hC S' hS'mem X' s' hS'flat.symm
    have hps'_sum : ps'.sum = i₀ * ps'.length :=
      sum_eq_mul_of_forall_eq fun p hp ↦ prefixCode_pure_a_unique hC (hps' p hp).2 hi₀_mem
    cases hmid : mid' with
    | none =>
      rw [hmid, hps'_sum] at hx'
      simp only [Option.map_none, Option.getD_none, add_zero] at hx'
      have hmod := congrArg (· % i₀) hx'
      rw [Nat.mul_mod_right] at hmod
      have hmod' : X' % i₀ = r := by
        simp only [X', Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      omega
    | some rs =>
      obtain ⟨hr1, hs1, hrs_mem⟩ := hmid' rs hmid
      have hr'_lt : rs.1 < i₀ := prefixCode_mixed_lt_pure_a hC hi₀_mem hrs_mem hs1
      rw [hmid, hps'_sum] at hx'
      simp only [Option.map_some, Option.getD_some] at hx'
      have hmod : X' % i₀ = rs.1 := by
        rw [hx', Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr'_lt]
      have hmod' : X' % i₀ = r := by
        simp only [X', Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      have hr_eq : rs.1 = r := hmod.symm.trans hmod'
      have hs_le : rs.2 ≤ ℓ := by
        have := hlen _ hrs_mem
        simp only [abWord, List.length_append, List.length_replicate] at this
        omega
      refine ⟨rs.2, hs_le, ?_⟩
      have hX_split : abWord X rs.2 = List.replicate (i₀ * (X / i₀)) .a ++ abWord rs.1 rs.2 := by
        rw [abWord, abWord, ← List.append_assoc, ← List.replicate_add, hr_eq, Nat.div_add_mod]
      rw [hX_split]
      exact append_mem_kstar (replicate_mul_mem_kstar hi₀_mem (X / i₀)) (mem_kstar_of_mem hrs_mem)

/-- **Structural Lemma B** (Case 3: both `a` and `b` unreadable): if all words of `C` have length
`≤ ℓ`, and for all `m ≥ M₀`, both `a^{m-x} b^{m-y} ∈ C*` and `a^{m-x} b^{2m-y} ∈ C*`, then for ALL
`X : ℕ` and ALL `Y ≥ ℓ`, `a^X b^Y ∈ C*`. -/
private theorem structural_lemma_B {C : Language BinChar} {ℓ x y M₀ : ℕ}
    (hC : IsPrefixCode C) (hlen : ∀ u ∈ C, u.length ≤ ℓ)
    (hdiag : ∀ m ≥ M₀, abWord (m - x) (m - y) ∈ C∗)
    (hdbl : ∀ m ≥ M₀, abWord (m - x) (2 * m - y) ∈ C∗) :
    ∀ (X Y : ℕ), ℓ ≤ Y → abWord X Y ∈ C∗ := by
  let m₀ := max M₀ (max x y + ℓ + 1)
  have hm₀_ge : M₀ ≤ m₀ := le_max_left _ _
  have hm₀_x : ℓ < m₀ - x := by omega
  have hm₀_y : ℓ < m₀ - y := by omega
  rcases Language.mem_kstar.mp (hdiag m₀ hm₀_ge) with ⟨S₀, hS₀flat, hS₀mem⟩
  obtain ⟨ps₀, mid₀, qs₀, hps₀, hmid₀, hqs₀, hx₀, hy₀⟩ :=
    factor_abWord hC S₀ hS₀mem (m₀ - x) (m₀ - y) hS₀flat.symm
  have hps₀_ne : ps₀ ≠ [] := by
    intro hnil
    rw [hnil, List.sum_nil, zero_add] at hx₀
    cases hmid : mid₀ with
    | none => rw [hmid] at hx₀; simp at hx₀; omega
    | some rs =>
      have hlen_rs := hlen _ (hmid₀ rs hmid).2.2
      simp only [abWord, List.length_append, List.length_replicate] at hlen_rs
      rw [hmid] at hx₀; simp only [Option.map_some, Option.getD_some] at hx₀; omega
  have hqs₀_ne : qs₀ ≠ [] := by
    intro hnil
    rw [hnil, List.sum_nil, add_zero] at hy₀
    cases hmid : mid₀ with
    | none => rw [hmid] at hy₀; simp at hy₀; omega
    | some rs =>
      have hlen_rs := hlen _ (hmid₀ rs hmid).2.2
      simp only [abWord, List.length_append, List.length_replicate] at hlen_rs
      rw [hmid] at hy₀; simp only [Option.map_some, Option.getD_some] at hy₀; omega
  obtain ⟨i₀, _, hps₀_eq⟩ := List.exists_cons_of_ne_nil hps₀_ne
  obtain ⟨j₀, _, hqs₀_eq⟩ := List.exists_cons_of_ne_nil hqs₀_ne
  obtain ⟨hi₀_pos, hi₀_mem⟩ := hps₀ i₀ (hps₀_eq ▸ List.mem_cons_self)
  obtain ⟨hj₀_pos, hj₀_mem⟩ := hqs₀ j₀ (hqs₀_eq ▸ List.mem_cons_self)
  -- Helper: any factorization of `abWord X Y ∈ C*` determines `j₀ ∣ Y` (if `X % i₀ = 0`)
  -- or `∃ s ≤ ℓ, abWord (X % i₀) s ∈ C ∧ s ≤ Y ∧ j₀ ∣ (Y - s)` (if `X % i₀ > 0`).
  have hdecomp : ∀ (X Y : ℕ), abWord X Y ∈ C∗ →
      (X % i₀ = 0 ∧ j₀ ∣ Y) ∨
      (X % i₀ ≠ 0 ∧ ∃ s, 1 ≤ s ∧ s ≤ ℓ ∧ abWord (X % i₀) s ∈ C ∧ s ≤ Y ∧ j₀ ∣ (Y - s)) := by
    intro X Y hXY
    rcases Language.mem_kstar.mp hXY with ⟨S, hSflat, hSmem⟩
    obtain ⟨ps, mid, qs, hps, hmid, hqs, hX, hY⟩ := factor_abWord hC S hSmem X Y hSflat.symm
    have hps_sum : ps.sum = i₀ * ps.length :=
      sum_eq_mul_of_forall_eq fun p hp ↦ prefixCode_pure_a_unique hC (hps p hp).2 hi₀_mem
    have hqs_sum : qs.sum = j₀ * qs.length :=
      sum_eq_mul_of_forall_eq fun q hq ↦ prefixCode_pure_b_unique hC (hqs q hq).2 hj₀_mem
    cases hmid_eq : mid with
    | none =>
      rw [hmid_eq, hps_sum] at hX
      rw [hmid_eq, hqs_sum] at hY
      simp only [Option.map_none, Option.getD_none, add_zero, zero_add] at hX hY
      left
      exact ⟨by rw [hX, Nat.mul_mod_right], ⟨qs.length, hY⟩⟩
    | some rs =>
      obtain ⟨hr1, hs1, hrs_mem⟩ := hmid rs hmid_eq
      have hr_lt : rs.1 < i₀ := prefixCode_mixed_lt_pure_a hC hi₀_mem hrs_mem hs1
      rw [hmid_eq, hps_sum] at hX
      rw [hmid_eq, hqs_sum] at hY
      simp only [Option.map_some, Option.getD_some] at hX hY
      have hmod : X % i₀ = rs.1 := by
        rw [hX, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr_lt]
      have hs_le : rs.2 ≤ ℓ := by
        have := hlen _ hrs_mem
        simp only [abWord, List.length_append, List.length_replicate] at this
        omega
      right
      refine ⟨by omega, rs.2, hs1, hs_le, hmod ▸ hrs_mem, by omega, ⟨qs.length, by omega⟩⟩
  -- Deduce `j₀ ∣ m` for every `m ≥ m₀`, hence `j₀ = 1` and `[.b] ∈ C`.
  have hj₀_dvd : ∀ m ≥ m₀, j₀ ∣ m := by
    intro m hm
    have hd1 := hdecomp (m - x) (m - y) (hdiag m (le_trans hm₀_ge hm))
    have hd2 := hdecomp (m - x) (2 * m - y) (hdbl m (le_trans hm₀_ge hm))
    rcases hd1 with ⟨hmod, ⟨k₁, hk₁⟩⟩ | ⟨hmod, s₁, _, _, hs₁C, hs₁le, ⟨k₁, hk₁⟩⟩
    · rcases hd2 with ⟨_, ⟨k₂, hk₂⟩⟩ | ⟨hne, _⟩
      · exact ⟨k₂ - k₁, by rw [Nat.mul_sub_left_distrib]; omega⟩
      · exact absurd hmod hne
    · rcases hd2 with ⟨h0, _⟩ | ⟨_, s₂, _, _, hs₂C, hs₂le, ⟨k₂, hk₂⟩⟩
      · exact absurd h0 hmod
      · have hs_eq : s₁ = s₂ := prefixCode_mixed_unique_b hC hs₁C hs₂C
        subst hs_eq
        exact ⟨k₂ - k₁, by rw [Nat.mul_sub_left_distrib]; omega⟩
  have hj₀_eq : j₀ = 1 := by
    have hd1 : j₀ ∣ m₀ := hj₀_dvd m₀ le_rfl
    have hd2 : j₀ ∣ (m₀ + 1) := hj₀_dvd (m₀ + 1) (by omega)
    have h1 : j₀ ∣ 1 := by
      have := Nat.dvd_sub hd2 hd1
      simpa using this
    exact Nat.dvd_one.mp h1
  have hb_mem : [BinChar.b] ∈ C := by
    simpa [hj₀_eq] using hj₀_mem
  -- Now cover arbitrary `(X, Y)` with `ℓ ≤ Y`.
  intro X Y hY
  let r := X % i₀
  by_cases hr : r = 0
  · have hX : X = i₀ * (X / i₀) := by have := Nat.div_add_mod X i₀; omega
    rw [abWord, hX]
    refine append_mem_kstar (replicate_mul_mem_kstar hi₀_mem (X / i₀)) ?_
    simpa [one_mul] using replicate_mul_mem_kstar (d := 1) (ch := .b) hb_mem Y
  · have hr_lt : r < i₀ := Nat.mod_lt X (by omega)
    let m := (m₀ + 1) * i₀ + x + r
    have hm_ge : M₀ ≤ m := by
      have : 1 * (m₀ + 1) ≤ i₀ * (m₀ + 1) := Nat.mul_le_mul_right (m₀ + 1) hi₀_pos
      dsimp only [m]
      nlinarith
    have hmod_m : (m - x) % i₀ = r := by
      have hsub : m - x = (m₀ + 1) * i₀ + r := by omega
      rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    rcases hdecomp (m - x) (m - y) (hdiag m hm_ge) with ⟨h0, _⟩ | ⟨_, s, _, hs_le, hsC, _, _⟩
    · exact absurd (hmod_m.symm.trans h0) hr
    · rw [hmod_m] at hsC
      have hsplit : abWord X Y =
          List.replicate (i₀ * (X / i₀)) .a ++ abWord r s ++ List.replicate (Y - s) .b := by
        rw [abWord, abWord, ← List.append_assoc, ← List.replicate_add,
          Nat.div_add_mod, List.append_assoc, ← List.replicate_add, Nat.add_sub_cancel' (by omega)]
      rw [hsplit]
      refine append_mem_kstar
        (append_mem_kstar (replicate_mul_mem_kstar hi₀_mem (X / i₀)) (mem_kstar_of_mem hsC)) ?_
      simpa [one_mul] using replicate_mul_mem_kstar (d := 1) (ch := .b) hb_mem (Y - s)

/-! ### Helper for bounding `τ`-word lengths on finite `RNFAwtw`s -/

private theorem exists_tau_len_bound {Q : Type} [Finite Q] (A : RNFAwtw Q BinChar) :
    ∃ ℓ : ℕ, ∀ q u, u ∈ A.tau q → u.length ≤ ℓ := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  refine ⟨Finset.univ.sup fun q ↦ (A.tau_finite q).toFinset.sup List.length, ?_⟩
  intro q u hu
  have hu' : u ∈ (A.tau_finite q).toFinset := (A.tau_finite q).mem_toFinset.mpr hu
  exact le_trans (Finset.le_sup (f := List.length) hu')
    (Finset.le_sup (f := fun q ↦ (A.tau_finite q).toFinset.sup List.length) (Finset.mem_univ q))

private theorem exists_abWord_of_prefix_before_b {X Y : ℕ} {u v : List BinChar}
    (h : abWord X Y = u ++ .b :: v) : ∃ s, u = abWord X s := by
  rcases subword_of_abWord h.symm with ⟨p, hu, hv, hpx⟩ | ⟨s, hu, _, _⟩
  · cases hxp : X - p with
    | zero =>
      have : p = X := by omega
      subst this
      exact ⟨0, by simpa [abWord] using hu⟩
    | succ d =>
      rw [hxp, abWord, List.replicate_succ, List.cons_append] at hv
      cases hv
  · exact ⟨s, hu⟩

/-! ### Theorem `ThmLveeNotInRDFAwtw`: `L_∨ ∉ L(RDFAwtw)` -/

private theorem stepsN_split {Q : Type*} {α : Type*} (A : RNFAwtw Q α) :
    ∀ (m n : ℕ) {c₁ c₃ : RNFAwtw.Config Q α},
      A.StepsN (m + n) c₁ c₃ → ∃ c₂, A.StepsN m c₁ c₂ ∧ A.StepsN n c₂ c₃ := by
  intro m
  induction m with
  | zero =>
    intro n c₁ c₃ h
    rw [Nat.zero_add] at h
    exact ⟨c₁, (RNFAwtw.stepsN_zero_iff A).mpr rfl, h⟩
  | succ m ih =>
    intro n c₁ c₃ h
    rw [Nat.succ_add, RNFAwtw.stepsN_succ_iff] at h
    rcases h with ⟨c, hs, h'⟩
    obtain ⟨c₂, h1, h2⟩ := ih n h'
    exact ⟨c₂, (RNFAwtw.stepsN_succ_iff A).mpr ⟨c, hs, h1⟩, h2⟩

private theorem stepsN_step_right {Q : Type*} {α : Type*} (A : RNFAwtw Q α) {t : ℕ}
    {c₁ c₂ c₃ : RNFAwtw.Config Q α} (h₁ : A.StepsN t c₁ c₂) (h₂ : A.Step c₂ c₃) :
    A.StepsN (t + 1) c₁ c₃ :=
  A.stepsN_trans h₁ ((RNFAwtw.stepsN_succ_iff A).mpr
    ⟨c₃, h₂, (RNFAwtw.stepsN_zero_iff A).mpr rfl⟩)

/-- **Theorem `ThmLveeNotInRDFAwtw`** (`main.tex:656-658`): the rational trace language
`L_∨ = { w ∈ {a, b}* | ∃ n ≥ 0, |w|_a = n ∧ (|w|_b = n ∨ |w|_b = 2n) }` is not accepted by any
repetitive `DFAwtw`. -/
theorem thmLveeNotInRDFAwtw : langVee ∉ ClassRDFAwtw BinChar := by
  intro hmem
  rcases (mem_classRDFAwtw_iff).mp hmem with ⟨Q, hQ, A, hdet, hlang⟩
  obtain ⟨⟨q₀, hq₀, _⟩, _, _⟩ := (RNFAwtw.isDeterministic_iff A).mp hdet
  obtain ⟨ℓ, hℓ⟩ := exists_tau_len_bound A
  -- Helper: from `q₀ (abWord X Y)` accepting and reaching `.state s (abWord X' Y')`, the latter
  -- accepts too.
  have hacc_ab : ∀ m, A.Steps (.state q₀ (abWord m m)) .accept := by
    intro m
    have hm : abWord m m ∈ A.language := by rw [hlang]; exact abWord_mem_langVee_eq m
    rcases (RNFAwtw.mem_language_iff A).mp hm with ⟨q', hq', hst⟩
    have hq_eq : q' = q₀ := ((RNFAwtw.isDeterministic_iff A).mp hdet).1.unique hq' hq₀
    exact hq_eq ▸ hst
  have hacc_ab2 : ∀ m, A.Steps (.state q₀ (abWord m (2 * m))) .accept := by
    intro m
    have hm : abWord m (2 * m) ∈ A.language := by rw [hlang]; exact abWord_mem_langVee_double m
    rcases (RNFAwtw.mem_language_iff A).mp hm with ⟨q', hq', hst⟩
    have hq_eq : q' = q₀ := ((RNFAwtw.isDeterministic_iff A).mp hdet).1.unique hq' hq₀
    exact hq_eq ▸ hst
  -- Step-invariant induction: at every step `t`, for all `X, Y ≥ M`, the run from `q₀ (a^X b^Y)`
  -- reaches `.state s (a^{X - x} b^{Y - y})` in exactly `t` steps!
  let Inv (t : ℕ) (s : Q) (x y M : ℕ) : Prop :=
    x ≤ M ∧ y ≤ M ∧
    ∀ X Y, M ≤ X → M ≤ Y →
      A.StepsN t (.state q₀ (abWord X Y)) (.state s (abWord (X - x) (Y - y)))
  have hstep_inv : ∀ t s x y M, Inv t s x y M →
      ∃ s' x' y' M', x ≤ x' ∧ y ≤ y' ∧ M ≤ M' ∧ Inv (t + 1) s' x' y' M' := by
    intro t s x y M ⟨hxM, hyM, hrun⟩
    by_cases ha : (A.delta s .a).Nonempty
    · -- Case 1: `a` is readable from `s` (deletes first `a`).
      rcases ha with ⟨s', hs'⟩
      refine ⟨s', x + 1, y, max M (x + 1), by omega, le_rfl, le_max_left _ _,
        by omega, by omega, ?_⟩
      intro X Y hX hY
      have hpre := hrun X Y (le_trans (le_max_left _ _) hX) (le_trans (le_max_left _ _) hY)
      have hst : A.Step (.state s (abWord (X - x) (Y - y)))
          (.state s' (abWord (X - (x + 1)) (Y - y))) := by
        have hw : abWord (X - x) (Y - y) = [] ++ .a :: abWord (X - (x + 1)) (Y - y) := by
          rw [abWord, abWord, show X - x = (X - (x + 1)) + 1 by omega, List.replicate_succ,
            List.cons_append, List.nil_append]
        exact RNFAwtw.Step.read (u := []) (a := .a) hw (Language.nil_mem_kstar _) hs'
      exact stepsN_step_right A hpre hst
    · have ha_empty : A.delta s .a = ∅ := Set.not_nonempty_iff_eq_empty.mp ha
      by_cases hb : (A.delta s .b).Nonempty
      · -- Case 2: `a` unreadable, `b` readable from `s` (deletes one `b` uniformly).
        rcases hb with ⟨s', hs'⟩
        have hno_b : ∀ u ∈ A.tau s, ∀ r, u ≠ .b :: r := by
          intro u hu r heq
          exact A.tau_disjoint_readable s u hu .b ⟨s', hs'⟩ (by rw [heq]; rfl)
        have hall : ∀ X ≥ M, ∃ r, abWord X r ∈ (A.tau s)∗ := by
          intro X hX
          let m := X + x
          have hmM : M ≤ m := by omega
          have hpre := hrun m m hmM hmM
          have hacc := hdet.steps_of_steps_accept
            ((A.steps_iff_exists_stepsN).mpr ⟨t, hpre⟩) (hacc_ab m)
          rw [RNFAwtw.steps_iff_exists_stepsN] at hacc
          rcases hacc with ⟨k, hk⟩
          cases k with
          | zero => rw [RNFAwtw.stepsN_zero_iff] at hk; cases hk
          | succ k' =>
            rw [RNFAwtw.stepsN_succ_iff] at hk
            rcases hk with ⟨cfg, hst, hk'⟩
            cases hst with
            | @read _ _ _ u v d hw hu hd =>
              cases d with
              | a => rw [ha_empty] at hd; exact hd.elim
              | b =>
                rw [show m - x = X by omega] at hw
                obtain ⟨r, rfl⟩ := exists_abWord_of_prefix_before_b hw
                exact ⟨r, hu⟩
            | rejectRead _ _ _ _ =>
              cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨k', hk'⟩)
            | acceptSentinel hw _ =>
              rw [show m - x = X by omega] at hw; exact ⟨m - y, hw⟩
            | rejectSentinel _ _ =>
              cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨k', hk'⟩)
            | gotoSentinel hw _ _ =>
              rw [show m - x = X by omega] at hw; exact ⟨m - y, hw⟩
        have hA := structural_lemma_A (A.tau_prefixCode s) (hℓ s) hno_b hall
        refine ⟨s', x, y + 1, max M (y + ℓ + 1), le_rfl, by omega, le_max_left _ _,
          by omega, by omega, ?_⟩
        intro X Y hX hY
        have hpre := hrun X Y (le_trans (le_max_left _ _) hX) (le_trans (le_max_left _ _) hY)
        obtain ⟨r, hr_le, hr_ks⟩ := hA (X - x)
        have hst : A.Step (.state s (abWord (X - x) (Y - y)))
            (.state s' (abWord (X - x) (Y - (y + 1)))) := by
          have hw : abWord (X - x) (Y - y) =
              abWord (X - x) r ++ .b :: List.replicate (Y - y - r - 1) .b := by
            rw [abWord, abWord, List.append_assoc]
            congr 1
            conv_lhs => rw [show Y - y = r + (Y - y - r - 1 + 1) by omega]
            rw [List.replicate_add, List.replicate_succ]
          have hres : abWord (X - x) r ++ List.replicate (Y - y - r - 1) .b =
              abWord (X - x) (Y - (y + 1)) := by
            rw [abWord, abWord, List.append_assoc, ← List.replicate_add,
              show r + (Y - y - r - 1) = Y - (y + 1) by omega]
          rw [← hres]
          exact RNFAwtw.Step.read hw hr_ks hs'
        exact stepsN_step_right A hpre hst
      · -- Case 3: both `a` and `b` are unreadable from `s` (sentinel transition!).
        have hb_empty : A.delta s .b = ∅ := Set.not_nonempty_iff_eq_empty.mp hb
        have hks_of_acc : ∀ {X Y}, A.Steps (.state s (abWord X Y)) .accept →
            abWord X Y ∈ (A.tau s)∗ := by
          intro X Y hacc
          rw [RNFAwtw.steps_iff_exists_stepsN] at hacc
          rcases hacc with ⟨k, hk⟩
          cases k with
          | zero => rw [RNFAwtw.stepsN_zero_iff] at hk; cases hk
          | succ k' =>
            rw [RNFAwtw.stepsN_succ_iff] at hk
            rcases hk with ⟨cfg, hst, hk'⟩
            cases hst with
            | read _ _ hd => cases ‹BinChar› <;> simp [ha_empty, hb_empty] at hd
            | rejectRead _ _ _ _ =>
              cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨k', hk'⟩)
            | acceptSentinel hw _ => exact hw
            | rejectSentinel _ _ =>
              cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨k', hk'⟩)
            | gotoSentinel hw _ _ => exact hw
        have hdiag : ∀ m ≥ M, abWord (m - x) (m - y) ∈ (A.tau s)∗ := fun m hm ↦
          hks_of_acc (hdet.steps_of_steps_accept
            ((A.steps_iff_exists_stepsN).mpr ⟨t, hrun m m hm hm⟩) (hacc_ab m))
        have hdbl : ∀ m ≥ M, abWord (m - x) (2 * m - y) ∈ (A.tau s)∗ := fun m hm ↦
          hks_of_acc (hdet.steps_of_steps_accept
            ((A.steps_iff_exists_stepsN).mpr ⟨t, hrun m (2 * m) hm (by omega)⟩) (hacc_ab2 m))
        have hB := structural_lemma_B (A.tau_prefixCode s) (hℓ s) hdiag hdbl
        cases hsent : A.sentinel s with
        | accept =>
          exfalso
          let m := max M (y + ℓ + 2)
          have hpre := hrun m (m + 1) (le_max_left _ _) (by omega)
          have hks := hB (m - x) (m + 1 - y) (by omega)
          have hmem_bad : abWord m (m + 1) ∈ A.language := by
            rw [RNFAwtw.mem_language_iff]
            exact ⟨q₀, hq₀, A.steps_trans ((A.steps_iff_exists_stepsN).mpr ⟨t, hpre⟩)
              (A.steps_single (RNFAwtw.Step.acceptSentinel hks hsent))⟩
          rw [hlang, abWord_mem_langVee_iff] at hmem_bad
          omega
        | reject =>
          exfalso
          let m := max M (y + ℓ)
          have hpre := hrun m m (le_max_left _ _) (le_max_left _ _)
          have hks := hB (m - x) (m - y) (by omega)
          have hrej : A.Steps (.state q₀ (abWord m m)) .reject :=
            A.steps_trans ((A.steps_iff_exists_stepsN).mpr ⟨t, hpre⟩)
              (A.steps_single (RNFAwtw.Step.rejectSentinel hks hsent))
          exact hdet.not_steps_accept_of_steps_reject hrej (hacc_ab m)
        | goto S =>
          have hSne : S.Nonempty := by
            by_contra hSempty
            have hSe : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSempty
            let m := max M (y + ℓ)
            have hacc := hdet.steps_of_steps_accept
              ((A.steps_iff_exists_stepsN).mpr ⟨t, hrun m m (le_max_left _ _) (le_max_left _ _)⟩)
              (hacc_ab m)
            rw [RNFAwtw.steps_iff_exists_stepsN] at hacc
            rcases hacc with ⟨k, hk⟩
            cases k with
            | zero => rw [RNFAwtw.stepsN_zero_iff] at hk; cases hk
            | succ k' =>
              rw [RNFAwtw.stepsN_succ_iff] at hk
              rcases hk with ⟨cfg, hst, hk'⟩
              cases hst with
              | read _ _ hd => cases ‹BinChar› <;> simp [ha_empty, hb_empty] at hd
              | rejectRead _ _ _ _ =>
                cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨k', hk'⟩)
              | acceptSentinel _ hacc' => rw [hsent] at hacc'; cases hacc'
              | rejectSentinel _ _ =>
                cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨k', hk'⟩)
              | gotoSentinel _ hgoto hs' =>
                rw [hsent, hSe] at hgoto
                cases hgoto
                exact hs'.elim
          rcases hSne with ⟨s', hs'⟩
          refine ⟨s', x, y, max M (y + ℓ), le_rfl, le_rfl, le_max_left _ _,
            by omega, by omega, ?_⟩
          intro X Y hX hY
          have hpre := hrun X Y (le_trans (le_max_left _ _) hX) (le_trans (le_max_left _ _) hY)
          have hks := hB (X - x) (Y - y) (by omega)
          have hst : A.Step (.state s (abWord (X - x) (Y - y)))
              (.state s' (abWord (X - x) (Y - y))) :=
            RNFAwtw.Step.gotoSentinel hks hsent hs'
          exact stepsN_step_right A hpre hst
  -- Build the infinite sequence `seq t = (s_t, x_t, y_t, M_t)` by recursion on `t`.
  let seq : ∀ t : ℕ, { p : Q × ℕ × ℕ × ℕ // Inv t p.1 p.2.1 p.2.2.1 p.2.2.2 } :=
    Nat.rec (motive := fun t ↦ { p : Q × ℕ × ℕ × ℕ // Inv t p.1 p.2.1 p.2.2.1 p.2.2.2 })
      ⟨(q₀, 0, 0, 0), ⟨le_rfl, le_rfl, fun X Y _ _ ↦ (RNFAwtw.stepsN_zero_iff A).mpr rfl⟩⟩
      (fun t prev ↦
        let h := hstep_inv t prev.1.1 prev.1.2.1 prev.1.2.2.1 prev.1.2.2.2 prev.2
        ⟨(h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
          h.choose_spec.choose_spec.choose_spec.choose),
          h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2⟩)
  -- Helper monotonicity of `x`, `y`, `M` along `seq`.
  have hmono_step : ∀ t,
      (seq t).1.2.1 ≤ (seq (t + 1)).1.2.1 ∧
      (seq t).1.2.2.1 ≤ (seq (t + 1)).1.2.2.1 ∧
      (seq t).1.2.2.2 ≤ (seq (t + 1)).1.2.2.2 := by
    intro t
    dsimp only [seq]
    let h := hstep_inv t (seq t).1.1 (seq t).1.2.1 (seq t).1.2.2.1 (seq t).1.2.2.2 (seq t).2
    exact ⟨h.choose_spec.choose_spec.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.choose_spec.choose_spec.2.1,
      h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1⟩
  have hmono : ∀ t₁ t₂, t₁ ≤ t₂ →
      (seq t₁).1.2.1 ≤ (seq t₂).1.2.1 ∧
      (seq t₁).1.2.2.1 ≤ (seq t₂).1.2.2.1 ∧
      (seq t₁).1.2.2.2 ≤ (seq t₂).1.2.2.2 := by
    intro t₁ t₂ hle
    induction hle with
    | refl => exact ⟨le_rfl, le_rfl, le_rfl⟩
    | @step k _ ih =>
      obtain ⟨h1, h2, h3⟩ := hmono_step k
      exact ⟨le_trans ih.1 h1, le_trans ih.2.1 h2, le_trans ih.2.2 h3⟩
  -- Pigeonhole on states `(seq t).1.1` for `t ≤ Fintype.card Q`.
  classical
  have : Fintype Q := Fintype.ofFinite Q
  obtain ⟨i₁, i₂, hne, hseq_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (f := fun i : Fin (Fintype.card Q + 1) ↦ (seq i.1).1.1) (by simp)
  have hlt_ex : ∃ α β : ℕ, α < β ∧ (seq α).1.1 = (seq β).1.1 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨i₁.1, i₂.1, hlt, hseq_eq⟩
    · exact ⟨i₂.1, i₁.1, hlt, hseq_eq.symm⟩
  rcases hlt_ex with ⟨α, β, hαβ, hs_eq⟩
  let s := (seq α).1.1
  let xα := (seq α).1.2.1
  let yα := (seq α).1.2.2.1
  let Mα := (seq α).1.2.2.2
  let xβ := (seq β).1.2.1
  let yβ := (seq β).1.2.2.1
  let Mβ := (seq β).1.2.2.2
  obtain ⟨hx_le, hy_le, hM_le⟩ := hmono α β (le_of_lt hαβ)
  let dx := xβ - xα
  let dy := yβ - yα
  have hrun_α := (seq α).2.2.2
  have hrun_β := (seq β).2.2.2
  have hxαM : xα ≤ Mα := (seq α).2.1
  have hyαM : yα ≤ Mα := (seq α).2.2.1
  -- Cycle lemma: from step `α` to step `β` takes `β - α` steps from `s` back to `s`.
  have hcycle : ∀ X Y, Mβ ≤ X → Mβ ≤ Y →
      A.StepsN (β - α) (.state s (abWord (X - xα) (Y - yα)))
        (.state s (abWord (X - xβ) (Y - yβ))) := by
    intro X Y hX hY
    have h1 := hrun_α X Y (le_trans hM_le hX) (le_trans hM_le hY)
    have h2 : A.StepsN (α + (β - α)) (.state q₀ (abWord X Y))
        (.state (seq β).1.1 (abWord (X - xβ) (Y - yβ))) :=
      Eq.ndrec (motive := fun n ↦ A.StepsN n (.state q₀ (abWord X Y))
          (.state (seq β).1.1 (abWord (X - xβ) (Y - yβ))))
        (hrun_β X Y hX hY) (by omega)
    obtain ⟨cfg, h2a, h2b⟩ := stepsN_split A α (β - α) h2
    have hcfg : cfg = .state s (abWord (X - xα) (Y - yα)) :=
      hdet.stepsN_deterministic h2a h1
    rw [hcfg, ← hs_eq] at h2b
    exact h2b
  -- Split on whether the cycle deletes 0 letters or ≥ 1 letters.
  let M := max Mβ (dx + dy + 2)
  by_cases hzero : dx = 0 ∧ dy = 0
  · have hxeq : xβ = xα := by omega
    have hyeq : yβ = yα := by omega
    have hloop : A.StepsN (β - α) (.state s (abWord (M - xα) (M - yα)))
        (.state s (abWord (M - xα) (M - yα))) := by
      have hc := hcycle M M (le_max_left _ _) (le_max_left _ _)
      rwa [hxeq, hyeq] at hc
    have hnotacc := hdet.not_steps_accept_of_cycle (by omega) hloop
    have hpre := hrun_α M M (le_trans hM_le (le_max_left _ _)) (le_trans hM_le (le_max_left _ _))
    exact hnotacc (hdet.steps_of_steps_accept
      ((A.steps_iff_exists_stepsN).mpr ⟨α, hpre⟩) (hacc_ab M))
  · -- Pump `(M + dx, M + dy)` to force `dx = dy ≥ 1`, then pump `(M + dx, 2M + dy)`.
    have hpos : 0 < dx + dy := by omega
    have hpump1 : abWord (M + dx) (M + dy) ∈ A.language := by
      rw [RNFAwtw.mem_language_iff]
      refine ⟨q₀, hq₀, ?_⟩
      have h1 := hrun_α (M + dx) (M + dy)
        (le_trans hM_le (by omega)) (le_trans hM_le (by omega))
      have h2 := hcycle (M + dx) (M + dy) (by omega) (by omega)
      rw [show M + dx - xβ = M - xα by omega, show M + dy - yβ = M - yα by omega] at h2
      have hpreM := hrun_α M M (le_trans hM_le (le_max_left _ _))
        (le_trans hM_le (le_max_left _ _))
      have h3 := hdet.steps_of_steps_accept
        ((A.steps_iff_exists_stepsN).mpr ⟨α, hpreM⟩) (hacc_ab M)
      exact A.steps_trans ((A.steps_iff_exists_stepsN).mpr ⟨α, h1⟩)
        (A.steps_trans ((A.steps_iff_exists_stepsN).mpr ⟨β - α, h2⟩) h3)
    rw [hlang, abWord_mem_langVee_iff] at hpump1
    have hdx_eq_dy : dx = dy := by omega
    have hpump2 : abWord (M + dx) (2 * M + dy) ∈ A.language := by
      rw [RNFAwtw.mem_language_iff]
      refine ⟨q₀, hq₀, ?_⟩
      have h1 := hrun_α (M + dx) (2 * M + dy)
        (le_trans hM_le (by omega)) (le_trans hM_le (by omega))
      have h2 := hcycle (M + dx) (2 * M + dy) (by omega) (by omega)
      rw [show M + dx - xβ = M - xα by omega, show 2 * M + dy - yβ = 2 * M - yα by omega] at h2
      have hpreM2 := hrun_α M (2 * M) (le_trans hM_le (le_max_left _ _))
        (le_trans hM_le (by omega))
      have h3 := hdet.steps_of_steps_accept
        ((A.steps_iff_exists_stepsN).mpr ⟨α, hpreM2⟩) (hacc_ab2 M)
      exact A.steps_trans ((A.steps_iff_exists_stepsN).mpr ⟨α, h1⟩)
        (A.steps_trans ((A.steps_iff_exists_stepsN).mpr ⟨β - α, h2⟩) h3)
    rw [hlang, abWord_mem_langVee_iff] at hpump2
    omega

/-! ### `ThmLvee`, `CorDFAwtwInNFAwtw`, and `CorSepRDFAwtwFromRNFAwtw` -/

/-- **Theorem `ThmLvee`** (`main.tex:402-404`, citing `[otto271]`): `L_∨` is not accepted by any
non-repetitive `DFAwtw`. -/
theorem thmLvee : langVee ∉ ClassDFAwtw BinChar := fun h ↦
  thmLveeNotInRDFAwtw (classDFAwtw_subset_classRDFAwtw BinChar h)

/-- **Corollary `CorDFAwtwInNFAwtw`** (`main.tex:408-410`): proper inclusion
`L(DFAwtw) ⊂ L(NFAwtw)` (witnessed by `L_∨` over `{a, b}`). -/
theorem corDFAwtwInNFAwtw : ClassDFAwtw BinChar ⊂ ClassNFAwtw BinChar :=
  ⟨classDFAwtw_subset_classNFAwtw BinChar, fun hsub ↦
    thmLvee (hsub (classNFAwtl_subset_classNFAwtw BinChar langVee_mem_classNFAwtl))⟩

/-- **Corollary `CorSepRDFAwtwFromRNFAwtw`** (`main.tex:799-801`): proper inclusion
`L(RDFAwtw) ⊂ L(RNFAwtw)` (witnessed by `L_∨` over `{a, b}`). -/
theorem corSepRDFAwtwFromRNFAwtw : ClassRDFAwtw BinChar ⊂ ClassRNFAwtw BinChar :=
  ⟨classRDFAwtw_subset_classRNFAwtw BinChar, fun hsub ↦
    thmLveeNotInRDFAwtw
      (hsub (classNFAwtw_subset_classRNFAwtw BinChar
        (classNFAwtl_subset_classNFAwtw BinChar langVee_mem_classNFAwtl)))⟩

end Papers.arxiv_2507_15315
