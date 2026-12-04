using System.Globalization;
using System.Text.RegularExpressions;
using System.Text.Unicode;

Console.WriteLine("Enter Isabelle code directory:");

//get directory
string codeDir = GetDirectory(); //C:\Users\Asus\source\repos\Bachelor\QKD\HOLCF

Console.WriteLine("Enter target directory:");

//get target directory
string targetDir = GetDirectory(); //C:\Users\Asus\source\repos\Bachelor\LatexCode\Arbeit\IsabelleCode

//Copy files from inital to target directory
string[] theories = GetTheoryFiles(codeDir);
string[] newTheories = [.. theories.Select((file) => Path.Combine(targetDir, Path.GetFileName(file)))];

for (int i = 0; i < newTheories.Length; i++)
{
    File.Copy(theories[i], newTheories[i], true);
    Console.WriteLine("Copy " + theories[i] + "\r\n->" + newTheories[i]);
}


//replace symbols in new files
string symbolFile = @"symbols";

var replacements = LoadSymbolMap(symbolFile);

for (int i = 0; i < newTheories.Length; i++)
{
    string text = File.ReadAllText(newTheories[i]);

    foreach (var (symbol, unicode) in replacements)
    {
        text = text.Replace(symbol, unicode);
    }

    File.WriteAllText(newTheories[i], text);
}

string GetDirectory()
{
    while (true)
    {
        Console.Write("Directory: ");

        string? dir = Console.ReadLine();

        if (dir is null)
            continue;

        if (!Directory.Exists(dir))
            continue;

        return dir;
    }
}

string[] GetTheoryFiles(string directory)
{
    string[] files = Directory.GetFiles(directory);

    return [.. files.Where((file) => Path.GetExtension(file) == ".thy")];
}

static Dictionary<string, string> LoadSymbolMap(string symbolFile)
{
    var replacements = new Dictionary<string, string>();

    string[] lines = File.ReadAllLines(symbolFile);

    var regex = new Regex(
        @"^\s*(?<symbol>\\<[^>]+>)\s+code:\s*0x(?<code>[0-9a-fA-F]+)"
    );

    foreach (string line in lines)
    {
        Match match = regex.Match(line);

        if (!match.Success)
            continue;

        string symbol = match.Groups["symbol"].Value;
        string hex = match.Groups["code"].Value;

        int codePoint = int.Parse(hex, NumberStyles.HexNumber);

        string unicode = char.ConvertFromUtf32(codePoint);

        replacements[symbol] = unicode;
    }

    return replacements;
}