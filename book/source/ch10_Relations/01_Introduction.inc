.. _properties:

Reflexive, symmetric, antisymmetric, transitive
-----------------------------------------------

Example
~~~~~~~

.. admonition:: Definition

   A relation :math:`\sim` on a type :math:`X` is *reflexive*, if for all :math:`x` of type
   :math:`X`, it is true that :math:`x\sim x`.

.. admonition:: Problem

   Prove that the relation :math:`|` on :math:`\mathbb{N}` is reflexive.

.. admonition:: Solution

   We must show that for all natural numbers :math:`x`, :math:`x\mid x`.  Indeed, let :math:`x` be a
   natural number; then :math:`x=x\cdot 1`.

.. code-block:: lean

   example : Reflexive ((·:ℕ) ∣ ·) := by
     dsimp [Reflexive]
     intro x
     use 1
     ring

.. admonition:: Definition

   A relation :math:`\sim` on a type :math:`X` is *symmetric*, if for all :math:`x` and :math:`y` of
   type :math:`X`, if :math:`x\sim y`, then :math:`y\sim x`.

.. admonition:: Problem

   Prove that the relation :math:`|` on :math:`\mathbb{N}` is not symmetric.

.. admonition:: Solution

   We must show that there exist natural numbers :math:`x` and :math:`y` such that, :math:`x\mid y`
   and :math:`y\not \mid x`.  Indeed, we have :math:`2=1\cdot 2`, so :math:`1\mid 2`, and
   :math:`2\cdot 0<1<2\cdot 1`, so :math:`2\not \mid 1`.

.. code-block:: lean

   example : ¬ Symmetric ((·:ℕ) ∣ ·) := by
     dsimp [Symmetric]
     push_neg
     use 1, 2
     constructor
     · use 2
       numbers
     · apply Nat.not_dvd_of_exists_lt_and_lt
       use 0
       constructor
       · numbers
       · numbers

.. admonition:: Definition

   A relation :math:`\sim` on a type :math:`X` is *antisymmetric*, if for all :math:`x` and
   :math:`y` of type :math:`X`, if :math:`x\sim y` and :math:`y\sim x`, then :math:`x=y`.

.. admonition:: Problem

   Prove that the relation :math:`|` on :math:`\mathbb{N}` is antisymmetric.

.. admonition:: Solution

   We first note the following fact (:math:`\star`): if :math:`m` and :math:`n` are natural numbers with :math:`m=0`
   and :math:`m\mid n`, then :math:`m=n`.  Indeed, since :math:`m\mid n` there exists a natural
   number :math:`k` such that :math:`n=mk`, and then

   .. math::

      m&=0\\
      &=0\cdot k\\
      &=mk\\
      &=n.

   We now return to the original problem.  We must show that for all natural numbers :math:`x` and :math:`y`, if :math:`x\mid y` and :math:`y\mid x`, then :math:`x=y`.  Indeed, let :math:`x` and :math:`y` be natural numbers and suppose :math:`x\mid y` and :math:`y\mid x`. If
   :math:`x=0` then by (:math:`\star`) we are done; likewise if :math:`y=0`.  Otherwise, :math:`x>0`,
   so since :math:`y\mid x` we have :math:`y\le x`
   and :math:`y>0`,
   and since :math:`x\mid y` we have :math:`x\le y`.  Putting these together, :math:`x=y`.

.. code-block:: lean

   example : AntiSymmetric ((·:ℕ) ∣ ·) := by
     have H : ∀ {m n}, m = 0 → m ∣ n → m = n
     · intro m n h1 h2
       obtain ⟨k, hk⟩ := h2
       calc m = 0 := by rw [h1]
         _ = 0 * k := by ring
         _ = m * k := by rw [h1]
         _ = n := by rw [hk]
     dsimp [AntiSymmetric]
     intro x y h1 h2
     obtain hx | hx := Nat.eq_zero_or_pos x
     · apply H hx h1
     obtain hy | hy := Nat.eq_zero_or_pos y
     · have : y = x := by apply H hy h2
       rw [this]
     apply le_antisymm
     · apply Nat.le_of_dvd hy h1
     · apply Nat.le_of_dvd hx h2

.. admonition:: Definition

   A relation :math:`\sim` on a type :math:`X` is *transitive*, if for all :math:`x`, :math:`y` and
   :math:`z` of type :math:`X`, if :math:`x\sim y` and :math:`y\sim z`, then :math:`x\sim z`.

.. admonition:: Problem

   Prove that the relation :math:`|` on :math:`\mathbb{N}` is transitive.

.. admonition:: Solution

   We must show that for all natural numbers :math:`a`, :math:`b` and :math:`c`, if :math:`a\mid b`
   and :math:`b\mid c` then :math:`a\mid c`.

   Indeed, let :math:`a`, :math:`b` and :math:`c` be natural numbers with these properties.  Since
   :math:`a\mid b` there exists a natural number :math:`k` such that :math:`b=ak`, and since
   :math:`b\mid c` there exists a natural number :math:`l` such that :math:`c=bl`.  We then have

   .. math::

      c&=bl\\
      &=(ak)l\\
      &=a(kl),

   so :math:`a\mid c`.

.. code-block:: lean

   example : Transitive ((·:ℕ) ∣ ·) := by
     dsimp [Transitive]
     intro a b c hab hbc
     obtain ⟨k, hk⟩ := hab
     obtain ⟨l, hl⟩ := hbc
     use k * l
     calc c = b * l := by rw [hl]
       _ = (a * k) * l := by rw [hk]
       _ = a * (k * l) := by ring

.. _equals_relation:

Example
~~~~~~~

.. admonition:: Problem

   Determine which of these properties hold for the relation :math:`=` on :math:`\mathbb{R}`:

   i. reflexive;
   ii. symmetric;
   iii. antisymmetric;
   iv. transitive.

.. code-block:: lean

   example : Reflexive ((·:ℝ) = ·) := by
     dsimp [Reflexive]
     intro x
     ring

   example : Symmetric ((·:ℝ) = ·) := by
     dsimp [Symmetric]
     intro x y h
     rw [h]

   example : AntiSymmetric ((·:ℝ) = ·) := by
     dsimp [AntiSymmetric]
     intro x y h1 h2
     rw [h1]

   example : Transitive ((·:ℝ) = ·) := by
     dsimp [Transitive]
     intro x y z h1 h2
     rw [h1, h2]

Example
~~~~~~~

.. admonition:: Problem

   Determine which of these properties hold for the relation :math:`\sim` on :math:`\mathbb{R}`, defined by, :math:`x\sim y` if :math:`(x-y)^2\leq 1`:

   i. reflexive;
   ii. symmetric;
   iii. antisymmetric;
   iv. transitive.

.. code-block:: lean

   local infix:50 "∼" => fun (x y : ℝ) ↦ (x - y) ^ 2 ≤ 1

   example : Reflexive (· ∼ ·) := by
     dsimp [Reflexive]
     intro x
     calc (x - x) ^ 2 = 0 := by ring
       _ ≤ 1 := by numbers

   example : Symmetric (· ∼ ·) := by
     dsimp [Symmetric]
     intro x y h
     calc (y - x) ^ 2 = (x - y) ^ 2 := by ring
       _ ≤ 1 := by rel [h]

   example : ¬ AntiSymmetric (· ∼ ·) := by
     dsimp [AntiSymmetric]
     push_neg
     use 1, 1.1
     constructor
     · numbers
     constructor
     · numbers
     · numbers

   example : ¬ Transitive (· ∼ ·) := by
     dsimp [Transitive]
     push_neg
     use 1, 1.9, 2.5
     constructor
     · numbers
     constructor
     · numbers
     · numbers

Example
~~~~~~~

Consider the following finite inductive type Hand.

.. code-block:: lean

   inductive Hand
     | rock
     | paper
     | scissors

Consider the following relation :math:`\prec` on the Hand type.

.. code-block:: lean

   @[reducible] def r : Hand → Hand → Prop
     | rock, rock => False
     | rock, paper => True
     | rock, scissors => False
     | paper, rock => False
     | paper, paper => False
     | paper, scissors => True
     | scissors, rock => True
     | scissors, paper => False
     | scissors, scissors => False

   local infix:50 " ≺ " => r

.. figure:: /_static/rock-paper-scissors.svg

.. admonition:: Problem

   Determine which of these properties hold for the relation :math:`\prec`:

   i. reflexive;
   ii. symmetric;
   iii. antisymmetric;
   iv. transitive.

.. code-block:: lean

   example : ¬ Reflexive (· ≺ ·) := by
     dsimp [Reflexive]
     push_neg
     use rock
     exhaust

   example : ¬ Symmetric (· ≺ ·) := by
     dsimp [Symmetric]
     push_neg
     use rock, paper
     exhaust

   example : AntiSymmetric (· ≺ ·) := by
     dsimp [AntiSymmetric]
     intro x y
     cases x <;> cases y <;> exhaust

   example : ¬ Transitive (· ≺ ·) := by
     dsimp [Transitive]
     push_neg
     use rock, paper, scissors
     exhaust

Exercises
~~~~~~~~~

1. Show that the relation :math:`<` on :math:`\mathbb{R}` is not symmetric.

   .. code-block:: lean

      example : ¬ Symmetric ((·:ℝ) < ·) := by
        sorry

2. Show that the relation :math:`\sim` on :math:`\mathbb{Z}`, defined by, :math:`x\sim y` if
   :math:`x\equiv y \mod 2`, is not antisymmetric.

   .. code-block:: lean

      local infix:50 "∼" => fun (x y : ℤ) ↦ x ≡ y [ZMOD 2]

      example : ¬ AntiSymmetric (· ∼ ·) := by
        sorry

3. Consider the following finite inductive type Little, and the following relation :math:`\sim` on
   the Little type. Determine which of these properties hold for the relation :math:`\sim`:

   i. reflexive;
   ii. symmetric;
   iii. antisymmetric;
   iv. transitive.

   .. code-block:: lean

      section
      inductive Little
        | meg
        | jo
        | beth
        | amy
        deriving DecidableEq

      open Little

      @[reducible] def s : Little → Little → Prop
        | meg, meg => True
        | meg, jo => True
        | meg, beth => True
        | meg, amy => True
        | jo, meg => True
        | jo, jo => True
        | jo, beth => True
        | jo, amy => False
        | beth, meg => True
        | beth, jo => True
        | beth, beth => False
        | beth, amy => True
        | amy, meg => True
        | amy, jo => False
        | amy, beth => True
        | amy, amy => True

      local infix:50 " ∼ " => s

   .. figure:: /_static/meg-jo-beth-amy.svg

   .. code-block:: lean

      example : Reflexive (· ∼ ·) := by
        sorry

      example : ¬ Reflexive (· ∼ ·) := by
        sorry

      example : Symmetric (· ∼ ·) := by
        sorry

      example : ¬ Symmetric (· ∼ ·) := by
        sorry

      example : AntiSymmetric (· ∼ ·) := by
        sorry

      example : ¬ AntiSymmetric (· ∼ ·) := by
        sorry

      example : Transitive (· ∼ ·) := by
        sorry

      example : ¬ Transitive (· ∼ ·) := by
        sorry

4. Determine which of these properties hold for the relation :math:`\sim` on :math:`\mathbb{Z}`,
   defined by, :math:`x\sim y` if :math:`y\equiv x+1\mod 5`:

   i. reflexive;
   ii. symmetric;
   iii. antisymmetric;
   iv. transitive.

   Also sketch (a representative portion of) this relation as a directed graph.

   .. code-block:: lean

      local infix:50 "∼" => fun (x y : ℤ) ↦ y ≡ x + 1 [ZMOD 5]

      example : Reflexive (· ∼ ·) := by
        sorry

      example : ¬ Reflexive (· ∼ ·) := by
        sorry

      example : Symmetric (· ∼ ·) := by
        sorry

      example : ¬ Symmetric (· ∼ ·) := by
        sorry

      example : AntiSymmetric (· ∼ ·) := by
        sorry

      example : ¬ AntiSymmetric (· ∼ ·) := by
        sorry

      example : Transitive (· ∼ ·) := by
        sorry

      example : ¬ Transitive (· ∼ ·) := by
        sorry

5. Determine which of these properties hold for the relation :math:`\sim` on :math:`\mathbb{Z}`,
   defined by, :math:`x\sim y` if :math:`x+y\equiv 0\mod 3`:

   i. reflexive;
   ii. symmetric;
   iii. antisymmetric;
   iv. transitive.

   Also sketch (a representative portion of) this relation as a directed graph.

   .. code-block:: lean

      local infix:50 "∼" => fun (x y : ℤ) ↦ x + y ≡ 0 [ZMOD 3]

      example : Reflexive (· ∼ ·) := by
        sorry

      example : ¬ Reflexive (· ∼ ·) := by
        sorry

      example : Symmetric (· ∼ ·) := by
        sorry

      example : ¬ Symmetric (· ∼ ·) := by
        sorry

      example : AntiSymmetric (· ∼ ·) := by
        sorry

      example : ¬ AntiSymmetric (· ∼ ·) := by
        sorry

      example : Transitive (· ∼ ·) := by
        sorry

      example : ¬ Transitive (· ∼ ·) := by
        sorry

6. Determine which of these properties hold for the relation :math:`\subseteq` on
   :math:`\mathcal{P}(\mathbb{N})`, the type of sets of natural numbers.

   i. reflexive;
   ii. symmetric;
   iii. antisymmetric;
   iv. transitive.

   Also sketch (a representative portion of) this relation as a directed graph.

   .. code-block:: lean

      example : Reflexive ((· : Set ℕ) ⊆ ·) := by
        sorry

      example : ¬ Reflexive ((· : Set ℕ) ⊆ ·) := by
        sorry

      example : Symmetric ((· : Set ℕ) ⊆ ·) := by
        sorry

      example : ¬ Symmetric ((· : Set ℕ) ⊆ ·) := by
        sorry

      example : AntiSymmetric ((· : Set ℕ) ⊆ ·) := by
        sorry

      example : ¬ AntiSymmetric ((· : Set ℕ) ⊆ ·) := by
        sorry

      example : Transitive ((· : Set ℕ) ⊆ ·) := by
        sorry

      example : ¬ Transitive ((· : Set ℕ) ⊆ ·) := by
        sorry

7. Determine which of these properties hold for the relation :math:`\prec` on :math:`\mathbb{R}^2`,
   defined by, :math:`(x_1, y_1) \prec (x_2,y_2)` if :math:`x_1\le x_2` and :math:`y_1\le y_2`:

   i. reflexive;
   ii. symmetric;
   iii. antisymmetric;
   iv. transitive.

   .. code-block:: lean

      local infix:50 "≺" => fun ((x1, y1) : ℝ × ℝ) (x2, y2) ↦ (x1 ≤ x2 ∧ y1 ≤ y2)

      example : Reflexive (· ≺ ·) := by
        sorry

      example : ¬ Reflexive (· ≺ ·) := by
        sorry

      example : Symmetric (· ≺ ·) := by
        sorry

      example : ¬ Symmetric (· ≺ ·) := by
        sorry

      example : AntiSymmetric (· ≺ ·) := by
        sorry

      example : ¬ AntiSymmetric (· ≺ ·) := by
        sorry

      example : Transitive (· ≺ ·) := by
        sorry

      example : ¬ Transitive (· ≺ ·) := by
        sorry
