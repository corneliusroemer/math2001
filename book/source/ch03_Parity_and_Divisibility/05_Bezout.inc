.. _bezout:

Bézout's identity
-----------------

.. _bezout_prob1:

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`n` be an integer and suppose that :math:`5n` is a multiple of :math:`8`.  Show that
   :math:`n` is also a multiple of :math:`8`.

.. admonition:: Solution

   Since :math:`8\mid 5n`, there exists an integer :math:`a` such that :math:`5n=8a`.  Then

   .. math::

      n &= -3  (5  n) + 16 n \\
      &= -3  (8  a) + 16  n \\
      & = 8 (-3 a + 2  n),

   so :math:`8\mid n`.

.. code-block:: lean

   example {n : ℤ} (hn : 8 ∣ 5 * n) : 8 ∣ n := by
     obtain ⟨a, ha⟩ := hn
     use -3 * a + 2 * n
     calc
       n = -3 * (5 * n) + 16 * n := by ring
       _ = -3 * (8 * a) + 16 * n := by rw [ha]
       _ = 8 * (-3 * a + 2 * n) := by ring

Such a problem will typically have many possible solutions.  Here is another solution.

.. admonition:: Solution

   Since :math:`8\mid 5n`, there exists an integer :math:`a` such that :math:`5n=8a`.  Then

   .. math::

      n &= 5 (5  n) - 24 n \\
      &= 5  (8  a) -24  n \\
      & = 8 (5 a - 3  n),

   so :math:`8\mid n`.

Try typing the variant solution up in Lean.

.. code-block:: lean

   example {n : ℤ} (hn : 8 ∣ 5 * n) : 8 ∣ n := by
     sorry

.. _bezout_prob2:

Example
~~~~~~~

.. admonition:: Problem

   Show that if for some integer :math:`n` we have that :math:`5` divides :math:`3n`, then :math:`5`
   also divides :math:`n`.

.. admonition:: Solution

   Since :math:`5\mid 3n`, there exists an integer :math:`x` such that :math:`3n=5x`.  Then

   .. math::

      n &= 2  (3  n) - 5 n \\
      &= 2  (5  x) - 5  n \\
      & = 5 (2x -  n),

   so :math:`5\mid n`.

.. code-block:: lean

   example {n : ℤ} (h1 : 5 ∣ 3 * n) : 5 ∣ n := by
     sorry

.. _bezout_prob3:

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`m` be an integer which is divisible by 8 and by 5.  Show that it is also divisible by
   40.

.. admonition:: Solution

   Since :math:`8\mid m`, there exists an integer :math:`a` such that :math:`m=8a`.
   Since :math:`5\mid m`, there exists an integer :math:`b` such that :math:`m=5b`.  Then

   .. math::

      m &= -15 m + 16 m\\
      &= -15 (8 a) + 16  m \\
      &= -15 (8  a) + 16  (5  b) \\
      & = 40 (-3  a + 2  b),

   so :math:`40\mid m`.

.. code-block:: lean

   example {m : ℤ} (h1 : 8 ∣ m) (h2 : 5 ∣ m) : 40 ∣ m := by
     obtain ⟨a, ha⟩ := h1
     obtain ⟨b, hb⟩ := h2
     use -3 * a + 2 * b
     calc
       m = -15 * m + 16 * m := by ring
       _ = -15 * (8 * a) + 16 * m := by rw [ha]
       _ = -15 * (8 * a) + 16 * (5 * b) := by rw [hb]
       _ = 40 * (-3 * a + 2 * b) := by ring

Exercises
~~~~~~~~~

1. Show that if 6 divides :math:`11n`, then it divides :math:`n`.

   .. code-block:: lean

      example {n : ℤ} (hn : 6 ∣ 11 * n) : 6 ∣ n := by
        sorry

2. Let :math:`a` be an integer and suppose that :math:`5a` is a multiple of :math:`7`.  Show that
   :math:`a` is also a multiple of :math:`7`.

   .. code-block:: lean

      example {a : ℤ} (ha : 7 ∣ 5 * a) : 7 ∣ a := by
        sorry

3. Suppose that 7 and 9 are both factors of some integer :math:`n`.  Show that 63 is also a factor of
   :math:`n`.

   .. code-block:: lean

      example {n : ℤ} (h1 : 7 ∣ n) (h2 : 9 ∣ n) : 63 ∣ n := by
        sorry

4. Let :math:`n` be an integer which is divisible by 5 and by 13.  Show that it is also divisible by
   65.

   .. code-block:: lean

      example {n : ℤ} (h1 : 5 ∣ n) (h2 : 13 ∣ n) : 65 ∣ n := by
        sorry
