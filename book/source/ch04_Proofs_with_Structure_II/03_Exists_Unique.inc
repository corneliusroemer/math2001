.. _exists_unique:

"There exists a unique"
-----------------------

Example
~~~~~~~

.. admonition:: Problem

   Show that there exists a unique real number :math:`a`, such that :math:`3a+1=7`.

.. admonition:: Solution

   We will show that 2 is the unique real number with this property.

   First, we show that 2 has this property.  Indeed, :math:`3\cdot 2+1=7`.

   Now, let :math:`y` be a real number for which :math:`3y+1=7`.  Then

   .. math::

      y &= \frac{(3 y + 1) - 1} {3}\\
      &= \frac{7 - 1}{ 3}\\
      &= 2.

.. code-block:: lean

   example : ∃! a : ℝ, 3 * a + 1 = 7 := by
     use 2
     dsimp
     constructor
     · numbers
     intro y hy
     calc
       y = (3 * y + 1 - 1) / 3 := by ring
       _ = (7 - 1) / 3 := by rw [hy]
       _ = 2 := by numbers

Example
~~~~~~~

.. admonition:: Problem

   Show that there exists a unique rational number :math:`x`, such that for every rational number
   :math:`a` between 1 and 3, :math:`(a-x)^2\le 1`.

.. admonition:: Solution

   We will show that 2 is the unique rational number with this property.

   Firstly, if :math:`a` is a rational number between 1 and 3, then :math:`-1 \le a-2 \le 1`, so by
   :numref:`Example %s <prove_sq_le_sq>`,

   .. math::

      (a-2)^2 &\le 1 ^ 2\\
      &=1.

   Now, let :math:`y` be a rational number for which,  for every rational number
   :math:`a` between 1 and 3, :math:`(a-y)^2\le 1`.

   Since 1 is between 1 and 3, :math:`(1-y)^2\le 1`, and since 3 is between 1 and 3,
   :math:`(3-y)^2\le 1`.

   So

   .. math::

      (y - 2) ^ 2 &= \frac{(1 - y) ^ 2 + (3 - y) ^ 2 - 2}{ 2}\\
      &\le  \frac{1 + 1 - 2}{2} \\
      & = 0.

   Also :math:`(y - 2) ^ 2\geq 0`, since squares are positive.  Thus
   :math:`(y - 2) ^ 2= 0`, so :math:`y - 2= 0`, and so :math:`y = 2`.

In Lean, the result of :numref:`Example %s <prove_sq_le_sq>` is available as the lemma ``sq_le_sq'``.

.. code-block:: lean

   example : ∃! x : ℚ, ∀ a, a ≥ 1 → a ≤ 3 → (a - x) ^ 2 ≤ 1 := by
     sorry

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`x` be a rational number, and suppose that there exists a unique rational number
   :math:`a` such that :math:`a^2=x`.  Show that :math:`x=0`.

More colloquially: the only rational number with a unique square root is 0.

.. admonition:: Solution

   We first show that :math:`-a=a`.  Indeed,

   .. math::

      (-a)^2&=a^2\\
      &=x,

   and since :math:`a` is the unique rational number such that :math:`a^2=x`, this means that
   :math:`-a=a`.

   It follows that

   .. math::

      a &= \frac{a - (-a)}{ 2}\\
      &=\frac{a-a}{2}\\
      & = 0.

   So :math:`x=0` also:

   .. math::

      x &= a ^ 2 \\
      &= 0 ^ 2\\
      & = 0.

.. code-block:: lean

   example {x : ℚ} (hx : ∃! a : ℚ, a ^ 2 = x) : x = 0 := by
     obtain ⟨a, ha1, ha2⟩ := hx
     have h1 : -a = a
     · apply ha2
       calc
         (-a) ^ 2 = a ^ 2 := by ring
         _ = x := ha1
     have h2 :=
       calc
         a = (a - -a) / 2 := by ring
         _ = (a - a) / 2 := by rw [h1]
         _ = 0 := by ring
     calc
       x = a ^ 2 := by rw [ha1]
       _ = 0 ^ 2 := by rw [h2]
       _ = 0 := by ring

.. _division_algorithm:

Example
~~~~~~~

The following is an important theorem about the integers, which we will prove later in the book, in
the exercises to :numref:`Section %s <constructive_division_algorithm>`.

.. admonition:: Theorem (the Division Algorithm)

   Let :math:`a` and :math:`b` be integers, with :math:`b` positive.  Then there exists a unique
   integer :math:`r` between 0 (inclusive) and :math:`b` (exclusive), such that
   :math:`a\equiv r\mod b`.

This lemma is what allows us to do case divisions according to congruence class modulo :math:`b`
(the Lean tactic ``mod_cases``).  But it's actually a bit more powerful, since the "uniqueness" part
of the statement provides extra information.

In the Lean library it is available in the following form:

.. code-block:: lean

   lemma Int.existsUnique_modEq_lt (a b : ℤ) (h : 0 < b) :
     ∃! r : ℤ, 0 ≤ r ∧ r < b ∧ a ≡ r [ZMOD b] :=

To understand this theorem better, let's prove just one of the infinitely many cases of this
theorem.

.. admonition:: Problem

   Show that there exists a unique integer :math:`r`, such that :math:`0\le r < 5` and
   :math:`14\equiv r\mod 5`.

.. admonition:: Solution

   We will show that the unique integer with this property is 4.

   First, we show that 4 has this property.  It is true that :math:`0\le 4 < 5`, and since
   :math:`14 - 4 = 5 \cdot 2` it is true that :math:`14\equiv r\mod 5`.

   Now, let :math:`r` be an integer for which :math:`0\le r < 5` and :math:`14\equiv r\mod 5`.  Then
   there exists an integer :math:`q` such that :math:`14-r=5q`.

   We have,

   .. math::

      5& \cdot 1 < 14 - r \\
      & = 5q,

   so since :math:`5` is positive, :math:`1<q`.  Similarly, we have

   .. math::

      5 q &= 14 - r \\
        & < 5 \cdot 3

   and so since :math:`5` is positive, :math:`q<3`.

   Therefore :math:`q` must be 2, the only integer
   strictly between 1 and 3.  So :math:`r=14-5\cdot 2=4`.

.. code-block:: lean

   example : ∃! r : ℤ, 0 ≤ r ∧ r < 5 ∧ 14 ≡ r [ZMOD 5] := by
     use 4
     dsimp
     constructor
     · constructor
       · numbers
       constructor
       · numbers
       use 2
       numbers
     intro r hr
     obtain ⟨hr1, hr2, q, hr3⟩ := hr
     have :=
       calc
         5 * 1 < 14 - r := by addarith [hr2]
         _ = 5 * q := by rw [hr3]
     cancel 5 at this
     have :=
       calc
         5 * q = 14 - r := by rw [hr3]
         _ < 5 * 3 := by addarith [hr1]
     cancel 5 at this
     interval_cases q
     addarith [hr3]

Exercises
~~~~~~~~~

1. Show that there exists a unique rational number :math:`x`, such that :math:`4x-3=9`.

   .. code-block:: lean

      example : ∃! x : ℚ, 4 * x - 3 = 9 := by
        sorry

2. Show that there exists a unique natural number :math:`n`, such that for all natural numbers
   :math:`a`, we have :math:`n\le a`.

   .. code-block:: lean

      example : ∃! n : ℕ, ∀ a, n ≤ a := by
        sorry

3. Show that there exists a unique integer :math:`r`, such that :math:`0\le r < 3` and
   :math:`11\equiv r\mod 3`.

   .. code-block:: lean

      example : ∃! r : ℤ, 0 ≤ r ∧ r < 3 ∧ 11 ≡ r [ZMOD 3] := by
        sorry
