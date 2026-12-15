import Std

/-!
# Uniformización de palabras
Las hipótesis sobre la función F se enuncian en Rules. El número d cuenta
los cortes, de modo que forest F d tiene d+1 factores, incluidos los vacíos.
-/
namespace Fertility
open List
abbrev Word := List Nat
abbrev Score := Word → Nat

def Below (w : Word) (b : Nat) := ∀ x ∈ w, x < b
def Guard (g : Score) (w : Word) (b : Nat) :=
  ∀ (p : Word) (z : Nat), b ≤ z → g (p ++ [z] ++ w) = 0

/-- L es la parte leída. Se suma una vez por cada corte de la parte restante. -/
def cuts (F G : Score) (L : Word) : Word → Nat
  | [] => F L * G []
  | x :: xs => F L * G (x :: xs) + cuts F G (L ++ [x]) xs

def forest (F : Score) : Nat → Score
  | 0 => F
  | d+1 => cuts F (forest F d) []

structure Rules (F : Score) (k d : Nat) : Prop where
  positive : 0 < k
  split : 0 < d
  pure : ∀ x r, F (replicate r x) = 1
  bad : ∀ (p : Word) a (t : Word), t ≠ [] → Below t a → F (p ++ [a] ++ t) = 0
  root : ∀ w m, Below w m → F (w ++ replicate k m) = forest F d w

variable {F G : Score} {k d : Nat} {w : Word} {b : Nat}

theorem below_append {u v : Word} :
    Below (u ++ v) b ↔ Below u b ∧ Below v b := by
  simp [Below, or_imp, forall_and]

theorem below_mono (h : Below w b) {c : Nat} (e : b ≤ c) : Below w c :=
  fun x hx => Nat.lt_of_lt_of_le (h x hx) e

theorem below_run {x r : Nat} (h : x < b) : Below (replicate r x) b := by
  intro y hy
  exact (mem_replicate.mp hy).2.symm ▸ h

theorem nonempty_run {r x : Nat} (h : 0 < r) : replicate r x ≠ [] := by
  cases r with
  | zero => omega
  | succ n => simp [replicate_succ]

theorem guard_base (R : Rules F k d) (hw : w ≠ []) (hb : Below w b) :
    Guard F w b := fun p z hz => R.bad p z w hw (below_mono hb hz)

/-- Un corte tardío deja una letra dominante en el primer factor. -/
theorem late (R : Rules F k d) (p t : Word) (a : Nat) (h : Below t a) :
    cuts F G (p ++ [a]) t = F (p ++ [a]) * G t := by
  have vanish (u v : Word) (hu : u ≠ []) (he : t = u ++ v) :
      cuts F G (p ++ [a] ++ u) v = 0 := by
    induction v generalizing u with
    | nil =>
      rw [cuts, R.bad p a u hu (by simpa [he] using h), Nat.zero_mul]
    | cons x xs ih =>
      have hsub : Below u a := (below_append.mp (he ▸ h : Below (u ++ x :: xs) a)).1
      rw [cuts, R.bad p a u hu hsub, Nat.zero_mul, Nat.zero_add, append_assoc]
      exact ih (u ++ [x]) (by simp) (by simp [he])
  cases t with
  | nil => rfl
  | cons x xs =>
    rw [cuts, vanish [x] xs (by simp) rfl, Nat.add_zero]

/-- Un corte temprano deja la letra a en el sufijo. Guard excluye ese sufijo. -/
theorem forced (R : Rules F k d) (p : Word) (a : Nat)
    (h : Below w a) (g : Guard G w a) :
    cuts F G [] (p ++ [a] ++ w) = F (p ++ [a]) * G w := by
  suffices aux : ∀ L s : Word, cuts F G L (s ++ [a] ++ w) =
      F (L ++ s ++ [a]) * G w by simpa using aux [] p
  intro L s
  induction s generalizing L with
  | nil =>
    have hz := g [] a (Nat.le_refl _)
    simp only [nil_append, singleton_append] at hz ⊢
    rw [cuts, hz, Nat.mul_zero, Nat.zero_add, late R L w a h, append_nil]
  | cons x xs ih =>
    have hz := g (x :: xs) a (Nat.le_refl _)
    simp only [cons_append] at hz ⊢
    rw [cuts, hz, Nat.mul_zero, Nat.zero_add, ih]
    simp

/-- Se puede volver a aplicar el lema al añadir otro bloque por la izquierda. -/
theorem guard_step (R : Rules F k d) (p : Word) (a : Nat)
    (h : Below w a) (g : Guard G w a) (hp : Below (p ++ [a]) b) :
    Guard (cuts F G []) (p ++ [a] ++ w) b := by
  intro u z hz
  rw [← append_assoc, ← append_assoc, forced R _ a h g]
  rw [append_assoc (u ++ [z]), R.bad u z _ (by simp) (below_mono hp hz), Nat.zero_mul]

def Filled (k n : Nat) (w : Word) :=
  ∀ x, count x w ≤ k ∧ (n ≤ x → count x w = 0 ∨ count x w = k)

def Uniform (k : Nat) (w : Word) := ∀ x, count x w = 0 ∨ count x w = k

/-- Las letras nuevas aparecen k veces y no afectan a las anteriores. -/
theorem fresh {n : Nat} (hb : Below w b) (hf : Filled k n w) :
    Filled k n (w ++ replicate k b) ∧ Filled k n (replicate k b ++ w) := by
  have aux (x : Nat) : count x w + count x (replicate k b) ≤ k ∧
      (n ≤ x → count x w + count x (replicate k b) = 0 ∨
        count x w + count x (replicate k b) = k) := by
    by_cases e : b = x
    · subst x
      have hn : b ∉ w := fun hm => Nat.lt_irrefl _ (hb b hm)
      simp [count_eq_zero_of_not_mem hn]
    · simpa [count_replicate, e] using hf x
  constructor
  · intro x; simpa only [count_append] using aux x
  · intro x; simpa only [count_append, Nat.add_comm (count x (replicate k b))] using aux x

theorem fill_one {n : Nat} (hf : Filled k (n+1) w) :
    Filled k n (w ++ replicate (k - count n w) n) := by
  intro x
  by_cases e : n = x
  · subst x
    simp [count_append, Nat.add_sub_of_le (hf n).1]
  · have hx := hf x
    simp [count_append, count_replicate, e]
    exact ⟨hx.1, fun h => hx.2 (by omega)⟩

/-- Se anteponen j bloques constantes, con valores b+j-1,...,b. -/
theorem prepend (R : Rules F k d) {n i : Nat} (hb : Below w b)
    (hf : Filled k n w) (hg : Guard (forest F i) w b) (j : Nat) :
    ∃ v, Below v (b+j) ∧ Filled k n v ∧
      forest F (i+j) v = forest F i w ∧ Guard (forest F (i+j)) v (b+j) := by
  induction j with
  | zero => exact ⟨w, hb, hf, rfl, hg⟩
  | succ j ih =>
    obtain ⟨v, hv, hfill, hval, hguard⟩ := ih
    let a := b+j
    let u := replicate k a
    have hu : Below u (a+1) := below_run (Nat.lt_succ_self _)
    have hend : ∃ p : Word, u = p ++ [a] := by
      have hk := R.positive
      unfold u
      cases k with
      | zero => omega
      | succ l => exact ⟨_, replicate_succ'⟩
    obtain ⟨p, hp⟩ := hend
    refine ⟨u ++ v, below_append.mpr ⟨hu, below_mono hv (Nat.le_succ _)⟩,
      (fresh hv hfill).2, ?_, ?_⟩
    · rw [Nat.add_succ, forest, hp, forced R p a hv hguard, ← hp]
      rw [show F u = 1 from R.pure _ _, Nat.one_mul, hval]
    · rw [Nat.add_succ, forest, hp]
      exact guard_step R p a hv hguard (hp ▸ hu)

/-- Un estado recuerda la última letra dominante para el siguiente paso. -/
def Ready (k n : Nat) (w : Word) :=
  Filled k n w ∧ ∃ (p : Word) (a b : Nat), w = p ++ [a] ∧ n ≤ a ∧ Below w b

theorem close_root (R : Rules F k d) {n i j : Nat} (hij : i+j = d)
    (hn : n ≤ b) (hb : Below w b) (hf : Filled k n w)
    (hg : Guard (forest F i) w b) :
    ∃ v, Ready k n v ∧ F v = forest F i w := by
  obtain ⟨v, hv, hfill, hval, _⟩ := prepend R hb hf hg j
  let m := b+j
  refine ⟨v ++ replicate k m, ⟨(fresh hv hfill).1, ?_⟩, ?_⟩
  · refine ⟨v ++ replicate (k-1) m, m, m+1, ?_, by unfold m; omega,
      below_append.mpr ⟨below_mono hv (Nat.le_succ _), below_run (Nat.lt_succ_self _)⟩⟩
    rw [append_assoc, ← replicate_succ', Nat.sub_add_cancel R.positive]
  · rw [R.root v m hv, ← hij]
    exact hval

theorem repair (R : Rules F k d) {n : Nat} (hw : Ready k (n+1) w) :
    ∃ v, Ready k n v ∧ F v = F w := by
  obtain ⟨hf, p, a, b, hp, ha, hb⟩ := hw
  by_cases h : count n w = k ∨ count n w = 0
  · refine ⟨w, ⟨?_, p, a, b, hp, by omega, hb⟩, rfl⟩
    intro x
    refine ⟨(hf x).1, fun hx => ?_⟩
    by_cases e : x = n
    · exact e ▸ h.symm
    · exact (hf x).2 (by omega)
  · let t := replicate (k - count n w) n
    have ht : t ≠ [] := nonempty_run (by have := (hf n).1; omega)
    have hta : Below t a := below_run ha
    have hab : a < b := hb a (by simp [hp])
    have hguard := guard_base R ht hta
    have hg : Guard (forest F 1) (w ++ t) b := by
      rw [hp]
      exact guard_step R p a hta hguard (hp ▸ hb)
    have hd := R.split
    obtain ⟨v, hv, he⟩ := close_root R (i:=1) (j:=d-1) (by omega) (by omega : n ≤ b)
      (below_append.mpr ⟨hb, below_mono hta (by omega)⟩) (fill_one hf) hg
    refine ⟨v, hv, he.trans ?_⟩
    change cuts F F [] (w ++ t) = F w
    rw [hp, forced R p a hta hguard, show F t = 1 from R.pure _ _, Nat.mul_one]

theorem finish_repairs (R : Rules F k d) {n : Nat} (h : Ready k n w) :
    ∃ v, Uniform k v ∧ F v = F w := by
  induction n generalizing w with
  | zero => exact ⟨w, fun x => (h.1 x).2 (Nat.zero_le _), rfl⟩
  | succ n ih =>
    obtain ⟨u, hu, he⟩ := repair R h
    obtain ⟨v, hv, hvu⟩ := ih hu
    exact ⟨v, hv, hvu.trans he⟩

/-- No se exige que la semilla tenga fertilidad positiva. -/
theorem uniformize (R : Rules F k d) (hw : w ≠ []) (hk : ∀ x, count x w ≤ k) :
    ∃ v, Uniform k v ∧ F v = F w := by
  have finite : ∃ b, Below w b := by
    refine ⟨w.foldr max 0 + 1, ?_⟩
    clear hw hk
    induction w with
    | nil => simp [Below]
    | cons x xs ih =>
      intro y hy
      simp only [foldr_cons]
      rcases mem_cons.mp hy with rfl | hy
      · omega
      · have := ih y hy
        omega
  obtain ⟨b, hb⟩ := finite
  have hf : Filled k b w := by
    intro x
    exact ⟨hk x, fun h => Or.inl (count_eq_zero_of_not_mem
      (fun hx => Nat.not_lt_of_ge h (hb x hx)))⟩
  obtain ⟨u, hu, he⟩ := close_root R (i:=0) (j:=d) (Nat.zero_add _)
    (Nat.le_refl b) hb hf (guard_base R hw hb)
  obtain ⟨v, hv, hvu⟩ := finish_repairs R hu
  exact ⟨v, hv, hvu.trans he⟩

end Fertility
